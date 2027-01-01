#!/usr/bin/env bash
# Use an authenticated local PalomarSubmission clone containing the pinned commit.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "Usage: $0 PALOMAR_SUBMISSION_CLONE PINNED_CON_RON NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
pipeline="$(realpath "$1")"
checker="$(realpath "$2")"
out="$(realpath -m "$3")"
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
prefix="$(lean --print-prefix)"
python3 -B verification/alignment.py
python3 -B verification/export.py --pipeline "$pipeline" --con-ron "$checker" --out "$out"
cd "$out"
judge_env=(env -i "HOME=$out/home" LANG=C.UTF-8 "PATH=$prefix/bin:/usr/bin:/bin")
sha256sum --check SHA256SUMS
(
  cd judge
  "${judge_env[@]}" TMPDIR=/tmp "$prefix/bin/lake" comparator --config "$out/protected.json" \
    --challenge-from-export "$out/Challenge.export" --solution-from-export "$out/Solution.export"
) 2>&1 | tee comparator.log
sha256sum --check SHA256SUMS
"${judge_env[@]}" "$checker" --jobs=2 --verified "$out/Solution.export" 2>&1 | tee con-ron.log
sha256sum --check SHA256SUMS
"${judge_env[@]}" RUST_BACKTRACE=0 "$prefix/bin/nanoda_bin" "$out/nanoda.json" 2>&1 | tee nanoda.log
sha256sum --check SHA256SUMS
echo "Local Comparator, Lean, con-ron and NanoDa checks completed."
