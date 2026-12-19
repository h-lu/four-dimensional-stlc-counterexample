#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
sha256sum -c SOURCE-SHA256SUMS
if grep -RInE '\b(sorry|admit|axiom|native_decide)\b' --include='*.lean' FourDimensionalSTLC \
    FourDimensionalSTLC.lean Main.lean ReplayTheorem1_1.lean VerifyPaperTheorem1_1.lean; then
  echo "Forbidden proof placeholder or extra axiom" >&2
  exit 1
fi
lake build FourDimensionalSTLC
lake env lean Main.lean
lake env leanchecker --fresh FourDimensionalSTLC.Thm1_1
report="$(mktemp)"
trap 'rm -f "$report"' EXIT
{ lake env lean ReplayTheorem1_1.lean; lake env lean VerifyPaperTheorem1_1.lean; } | tee "$report"
python3 - "$report" <<'PY'
import re
import sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("FourDimensionalSTLC.base_stlc_proved",
             "FourDimensionalSTLC.theorem1_1_proved", "paperTheoremOneOne"):
    match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", text)
    if match is None or not set(map(str.strip, match[1].split(","))) <= allowed:
        raise SystemExit(f"Unexpected or missing axiom report for {name}")
print("Theorem 1.1, including the paper's universal jet quantifier, verified.")
PY
