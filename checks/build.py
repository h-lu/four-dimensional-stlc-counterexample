"""Typeset one self-contained source in a fresh directory within the worktree."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def typeset(name, compare=False):
    source = Path(f"{name}.tex")
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    # pdfTeX would otherwise include the random output path in the trailer ID.
    entry = (rf"\pdftrailerid{{{digest}}}\pdfinfoomitdate=1 "
             rf"\pdfinfo{{/SourceSHA256 ({digest})}}\input{{{source}}}")
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797638400", FORCE_SOURCE_DATE="1", TZ="UTC")
    output = Path(".build")
    output.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        directory = Path(tmp)
        command = [
            "pdflatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
            "-interaction=nonstopmode", f"-output-directory={tmp}", f"-jobname={name}", entry
        ]
        for _ in range(3):
            result = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, errors="replace")
            if result.returncode:
                raise SystemExit(result.stdout)
        log = directory / f"{name}.log"
        shutil.copyfile(log, output / log.name)
        issues = re.findall(r"^.*(?:Warning|Overfull|Missing character|Error).*$",
                            log.read_text(errors="replace"), flags=re.MULTILINE)
        if issues:
            raise SystemExit("\n".join(issues))
        if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"{source} changed during typesetting")
        pdf = directory / f"{name}.pdf"
        if compare:
            if pdf.read_bytes() != Path(pdf.name).read_bytes():
                raise SystemExit(f"{pdf.name} differs from a fresh local build")
            print(f"{name}: identical to the fresh build")
        else:
            pdf.replace(pdf.name)
    print(f"{source}  {digest}")
    print(f"{name}.pdf  {hashlib.sha256(Path(pdf.name).read_bytes()).hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("document", choices=["paper", "memo"])
    parser.add_argument("--compare", action="store_true", help="compare without replacing the PDF")
    options = parser.parse_args()
    typeset(options.document, options.compare)
