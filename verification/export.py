#!/usr/bin/env python3
"""Prepare local two-root exports with the pinned PalomarSubmission helpers.

This is a reproducibility aid for this source tree. It does not run Actions,
replace the verifier's isolation, or decide whether a submission passes.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

PIN = "e6254aed82dfc3bace3b4a7109c2c29a1cca56e8"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ROOT = Path(__file__).resolve().parents[1]


def run(*cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def get(*cmd):
    return run(*cmd, text=True, stdout=subprocess.PIPE).stdout.strip()


def require(condition, detail):
    if not condition:
        raise SystemExit(detail)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def prepare(args, pipeline):
    # Import only the pinned Git object, never a caller's working-tree scripts.
    archive = run("git", "-C", args.pipeline, "archive", PIN, stdout=subprocess.PIPE)
    run("tar", "-x", "-C", pipeline, input=archive.stdout)
    sys.path.insert(0, str(pipeline))
    os.environ["PALOMAR_EXECUTION_PROFILE"] = "palomar-standard-v1"
    from scripts import verify_submission as v

    os.chdir(ROOT)
    run("sha256sum", "--quiet", "-c", "verification/sources.sha256")
    toolchain = Path("lean-toolchain").read_text().strip()
    prefix = Path(get("lean", "--print-prefix")).resolve()
    require(get("lean", "--githash") == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "Wrong Lean")
    tools = v.toolchain_tools(prefix, toolchain)
    checker = json.loads((pipeline / "checker-revisions.json").read_text())["checkers"][toolchain]
    require(digest(args.con_ron) == checker["binary_sha256"]["con-ron"], "Wrong con-ron binary")
    pkgs = v.manifest_packages(ROOT)
    dirs = {p["name"]: v.package_checkout(ROOT, p, checkout=ROOT) for p in pkgs}
    require(len(dirs) == 9 and dirs["mathlib"].is_dir(), "Unexpected package set")
    v.check_mathlib_toolchain(ROOT, pkgs, checkout=ROOT, project_toolchain=toolchain,
                              project_toolchain_path="lean-toolchain")
    # Local pin/closure checks. Palomar authenticates the public Git history independently.
    expected = {"mathlib": ("leanprover-community/mathlib4", MATHLIB)}
    for p in v.manifest_packages(dirs["mathlib"]):
        expected[p["name"]] = (p["repository"], p["revision"])
    require({p["name"]: (p["repository"], p["revision"]) for p in pkgs} == expected,
            "Manifest does not match Mathlib's pins")
    for name, directory in dirs.items():
        git = ["git", "--no-optional-locks", "-C", directory]
        require(get(*git, "rev-parse", "HEAD") == expected[name][1], f"Wrong {name} checkout")
        run(*git, "diff", "--exit-code", "--quiet", "HEAD", "--")
    for name in ("Challenge", "Solution"):
        require(v.shadowing_dependency(name, pkgs, source=ROOT, checkout=ROOT) is None,
                f"Shadowed module {name}")
    out = args.out
    require(not out.is_relative_to(ROOT), "Choose a fresh output directory outside the source tree")
    out.mkdir(mode=0o700, parents=True)
    for name in ["judge", "canonical", "statement", "home", "tmp"]:
        (out / name).mkdir()
    config = v.protected_comparator_config(ROOT / "comparator.json", out / "protected.json",
                                           kernels=v.protected_kernels(tools))
    config.chmod(0o400)
    cfg = v.validate_protected_comparator_config(config, kernels=v.protected_kernels(tools))
    targets = v.comparator_export_targets(cfg, v.primitive_targets(prefix))
    (out / "roots.txt").write_text("\n".join(targets) + "\n")
    print(f"PalomarSubmission {PIN}", flush=True)
    print("Export roots:", *targets, flush=True)
    statement = out / "statement" / "Challenge.lean"
    shutil.copyfile(ROOT / "Challenge.lean", statement)
    statement.chmod(0o400)
    alias = cfg["challenge_module"]
    olean = (out / "canonical" / v.module_source_suffix(alias)).with_suffix(".olean")
    olean.parent.mkdir(parents=True)
    libs = [prefix / "lib/lean"] + [p / ".lake/build/lib/lean" for _, p in sorted(dirs.items())]
    libs = [d for d in libs if d.is_dir()]
    # No submitted project library or Lake configuration participates in the statement.
    env = dict(HOME=str(out / "home"), TMPDIR=str(out / "tmp"), LANG="C.UTF-8",
               PATH=f"{prefix}/bin:/usr/bin:/bin", LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=os.pathsep.join(map(str, libs)),
               LEAN_SRC_PATH=os.pathsep.join(map(str, dirs.values())))
    header = v.parse_lean_header(run(tools["lean"], "--deps-json", statement,
                                     cwd=statement.parent, env=env, text=True,
                                     stdout=subprocess.PIPE).stdout)
    require(header.is_module and len(header.imports) == 5 and
            all(n.startswith("Mathlib.") for n in header.imports), "Unexpected Challenge header")
    # Compare each directly imported source with the pinned Git object.
    # Palomar separately authenticates the allowlist and the full dependency graph.
    deps = run(tools["lean"], "--src-deps", statement, cwd=statement.parent, env=env,
               text=True, stdout=subprocess.PIPE).stdout.splitlines()
    sources = {Path(x).resolve() for x in deps if x}
    direct = {dirs["mathlib"] / v.module_source_suffix(n) for n in header.imports}
    require(sources == direct | {prefix / "src/lean/Init.lean"} and
            all(v.source_matches_checkout(p, dirs["mathlib"]) for p in direct),
            "Unexpected or changed Challenge source")
    print("Direct source check against local pins: Init and five Mathlib modules", flush=True)
    run(tools["lean"], "-o", olean, statement, cwd=statement.parent, env=env)
    protected = {p: digest(p) for p in (config, statement, out / "roots.txt")}
    for part in v.canonical_challenge_artifacts(olean, module_system=True):
        require(part.is_file() and not part.is_symlink(), f"Missing {part.name}")
        part.chmod(0o400)
        protected[part] = digest(part)
    env["LEAN_PATH"] = v.protected_lean_path(olean, libs, "", protected_root=out / "canonical")
    for module, filename in [(alias, "Challenge.export"), (cfg["solution_module"], "Solution.export")]:
        if filename == "Solution.export":
            run("lake", "build", "Solution")
            env["LEAN_PATH"] = v.protected_lean_path(olean, libs, get("lake", "env", "printenv", "LEAN_PATH"),
                                                     protected_root=out / "canonical")
            require(all(p.is_file() and not p.is_symlink() and digest(p) == h
                        for p, h in protected.items()), "Protected input changed during build")
        export = out / filename
        with export.open("xb") as f:
            run(tools["leanexport"], module, "--", *targets, cwd=out, env=env, stdout=f)
        v.verify_export(export)
        export.chmod(0o400)
        protected[export] = digest(export)
        print(filename, export.stat().st_size, "bytes", protected[export], flush=True)
    require(all(p.is_file() and not p.is_symlink() and digest(p) == h
                for p, h in protected.items()), "Protected input changed during export")
    require(digest(statement) == digest(ROOT / "Challenge.lean"), "Statement changed")
    run("sha256sum", "--quiet", "-c", "verification/sources.sha256")
    nano = dict(use_stdin=False, export_file_path=str(out / "Solution.export"),
                permitted_axioms=cfg["permitted_axioms"], unpermitted_axiom_hard_error=False,
                num_threads=v.NANODA_THREADS, nat_extension=True, string_extension=True)
    (out / "nanoda.json").write_text(json.dumps(nano, indent=2) + "\n")
    (out / "nanoda.json").chmod(0o400)
    files = ["protected.json", "roots.txt", "Challenge.export", "Solution.export", "nanoda.json"]
    (out / "SHA256SUMS").write_text("".join(f"{digest(out / p)}  {p}\n" for p in files))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--pipeline", "--con-ron", "--out"):
        parser.add_argument(flag, required=True, type=lambda p: Path(p).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        prepare(parser.parse_args(), Path(tmp))
