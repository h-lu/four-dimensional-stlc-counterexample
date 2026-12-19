#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
sha256sum -c verification/sources.sha256
lake build
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false verification/Check.lean | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys
expected = set(re.findall(r'^#print axioms (\S+)', Path('verification/Check.lean').read_text(), re.M))
main = {'STLC.theorem_1_1', 'STLC.theorem_1_2', 'Paper.check11', 'Paper.check12'}
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(sys.argv[1]).read_text())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert main <= expected and {n for n, _ in reports} == expected, 'Missing theorem or axiom report'
for name, deps in reports:
    assert {d.strip() for d in deps.split(',') if d.strip()} <= allowed, f'Unexpected axiom in {name}'
PY
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false verification/Inspect.lean
lake env leanchecker -v STLC Paper Audit
lake env leanchecker --fresh -v Audit
