#!/usr/bin/env python3
"""Check this port against the published file digests, without downloading anything."""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "verification/UPSTREAM.sha256"
LOCK_HASH = "633b85e8a62d0775014bca1bed2264b1cd7f4c9273f9aa908c900518fa6e06fc"


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def undo_port(path):
    # Invert exactly the header/visibility changes and the single dead tactic removal.
    header, body = (ROOT / path).read_text().removeprefix("module\n\n").split("\n\n", 1)
    header = re.sub(r"^public import ", "import ", header, flags=re.M)
    body = body.removeprefix("@[expose] public section\n\n")
    if path == "STLC/Join.lean":
        line = "  convert mul_le_mul_of_nonneg_left hh (abs_nonneg k) using 1"
        check(body.count(line + "\n") == 1, "Unexpected edit to Lip.shift")
        body = body.replace(line + "\n", line + " <;> try rfl\n")
    return (header + "\n\n" + body).encode()


def without_docs(text):
    # These files have non-nested documentation comments. Preserve all other syntax.
    return [s for s in re.sub(r"/-(?:!|-).*?-/", "", text, flags=re.S).splitlines() if s.strip()]


def main(upstream):
    check(sha(LOCK.read_bytes()) == LOCK_HASH, "Wrong upstream checksum list")
    records = [line.split("  ", 1) for line in LOCK.read_text().splitlines()]
    if upstream:
        for digest, name in records:
            check(sha((upstream / name).read_bytes()) == digest, f"Upstream mismatch: {name}")
        print(f"Verified {len(records)} original public files")
    ported = set()
    for digest, name in records:
        if name.startswith("formalization/verification/") or not name.endswith(".lean"):
            continue
        path = name.removeprefix("formalization/")
        check(sha(undo_port(path)) == digest, f"Port mismatch: {path}")
        ported.add(path)
    check(len(ported) == 25, "Missing substantive module")
    print("All 25 original proof, statement and audit modules match after reversing the port")

    files = ported | {"Challenge.lean", "Solution.lean", "verification/Check.lean",
                      "verification/Inspect.lean"}
    actual = {str(f.relative_to(ROOT)) for f in ROOT.rglob("*.lean")
              if not {".git", ".lake"}.intersection(f.relative_to(ROOT).parts)}
    check(actual == files, f"Unexpected source list: {actual ^ files}")
    for name in sorted(files):
        f = ROOT / name
        check(f.is_file() and not f.is_symlink(), f"Irregular source: {name}")
        raw = f.read_bytes()
        text = raw.decode()
        lines = text.count("\n") + int(not text.endswith("\n"))
        check(text.startswith("module\n") and lines <= 10000, f"Header or line count: {name}")
        if name == "Challenge.lean":
            check(lines <= 1000 and len(raw) <= 102400, "Challenge too large")
            check(text.count("sorry") == 2, "Expected two statement placeholders")
        else:
            check("sorry" not in text, f"Unexpected placeholder in {name}")
        check(not re.search(r"\b(?:admit|axiom|native_decide|ofReduceBool|ofReduceNat)\b",
                            re.sub(r'"[^"\n]*"', "", text)), f"Unexpected token in {name}")

    paper = (ROOT / "Paper.lean").read_text()
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()
    signature, statements = paper.split("def statement11 : Prop :=\n")
    check(without_docs(challenge.split("/-- Theorem 1.1.")[0]) == without_docs(signature),
          "Challenge definitions or imports differ from Paper.lean")
    bodies = statements.split("\nend Paper")[0].split("def statement12 : Prop :=\n")
    names = []
    for num, body in zip(("1_1", "1_2"), bodies, strict=True):
        name = f"theorem_{num}"
        names.append(f"Paper.{name}")
        statement = f"theorem {name} :\n" + body.strip("\n") + " := by\n  "
        check(challenge.count(statement + "sorry\n") == 1, f"Challenge mismatch: {name}")
        proof = "exact check" + num.replace("_", "")
        check(solution.count(statement + proof + "\n") == 1, f"Solution mismatch: {name}")
    check(json.loads((ROOT / "comparator.json").read_text()) == {
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": names, "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}, "Comparator mismatch")
    print("Paper definitions and both full theorem types match in Challenge and Solution")
    print("Comparator targets:", ", ".join(names))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="optional checkout of 6953e66695d086ca32c725e39c96f580ec72e622")
    main(parser.parse_args().upstream)
