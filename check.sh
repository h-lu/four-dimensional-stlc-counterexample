#!/usr/bin/env bash
# Local checks of the proof development. The external replay has its own entry point.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
sha256sum --check verification/sources.sha256
python3 -B verification/alignment.py "$@"
lake build Solution
lake build
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false verification/Check.lean | tee "$log"
python3 -B - "$log" <<'PY'
from pathlib import Path
import json
import re
import sys

config = json.loads(Path('comparator.json').read_text())
expected = set(re.findall(r'^#print axioms (\S+)', Path('verification/Check.lean').read_text(), re.M))
main = {'STLC.theorem_1_1', 'STLC.theorem_1_2', 'Paper.check11', 'Paper.check12', *config['theorem_names']}
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(sys.argv[1]).read_text())
if not main <= expected or len(reports) != len(expected) or {n for n, _ in reports} != expected:
    sys.exit('Missing or duplicate theorem or axiom report')
allowed = set(config['permitted_axioms'])
for name, deps in reports:
    actual = {d.strip() for d in deps.split(',') if d.strip()}
    if not actual <= allowed or (name in main and actual != allowed):
        sys.exit(f'Unexpected axiom report for {name}: {actual}')
print(f'Checked {len(expected)} axiom reports, including all six theorem entries')
PY
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false verification/Inspect.lean

# Each invocation gets a fresh process. STLC.lean is a zero-declaration import file.
for file in STLC/*.lean Paper.lean Audit.lean Solution.lean; do
  module="${file%.lean}"
  lake env leanchecker -v "${module//\//.}"
done
(ulimit -s 65536 && lake env leanchecker --fresh -v Solution)
sha256sum --quiet --check verification/sources.sha256
