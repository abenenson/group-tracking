#!/usr/bin/env bash
# Build every module with warnings as errors and audit the indexed declarations.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build --wfail GroupTracking
python3 -IB scripts/check-index.py
python3 -IB scripts/check-paper.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
log="$tmp/axioms"
checks=(Verify/*.lean)
# Audit the additional contraction results cited by the paper.
cat > "$tmp/Contraction.lean" <<'LEAN'
import GroupTracking
#print axioms GroupTracking.Contraction.group_iteration
#print axioms GroupTracking.Contraction.diameter
#print axioms GroupTracking.Contraction.risk_bounds
#print axioms GroupTracking.Contraction.sketch_min
#print axioms GroupTracking.Contraction.limiting_risk
#print axioms GroupTracking.Contraction.sketch_attainable
#print axioms GroupTracking.Contraction.dense_product
#print axioms GroupTracking.Contraction.path_pack
#print axioms GroupTracking.Contraction.sketch_linear
#print axioms GroupTracking.Contraction.cubeCap_le_exp
LEAN
# Compile checks in dependency order. Only the verification modules use this temporary path.
mkdir "$tmp/Verify"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  out=$1
  shift
  for check in "$@"; do
    echo "Checking $check" >&2
    lean -DautoImplicit=false -DwarningAsError=true -o "$out/${check%.lean}.olean" "$check"
  done
  lean -DautoImplicit=false -DwarningAsError=true Verify.lean
  lean -DautoImplicit=false -DwarningAsError=true --stdin < "$out/Contraction.lean"
' verify "$tmp" "${checks[@]}" | tee "$log"

python3 -IB - "$log" "${checks[@]}" "$tmp/Contraction.lean" <<'PY'
from pathlib import Path
import re
import sys

expected = []
for check in sys.argv[2:]:
    names = re.findall(r"^#print axioms (GroupTracking\.[\w.]+)$", Path(check).read_text(), re.M)
    if not names:
        sys.exit(f"No axiom checks in {check}")
    print(f"{Path(check).name}: {len(names)} reports")
    expected.extend(names)
if not expected or len(expected) != len(set(expected)):
    sys.exit("The verification index must be nonempty and free of duplicates.")
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = []
for entry in re.split(r"\n(?=')", Path(sys.argv[1]).read_text().strip()):
    report = re.fullmatch(
        r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]+)\])",
        entry.strip())
    if not report:
        sys.exit(f"Malformed axiom report: {entry}")
    if report[2]:
        extra = {a.strip() for a in report[2].split(",")} - allowed
        if extra:
            sys.exit(f"Unexpected axioms for {report[1]}: {extra}")
    found.append(report[1])
if sorted(found) != sorted(expected):
    sys.exit("Expected one report per verified declaration.")
print(f"Verified {len(found)} axiom reports.")
PY
sources=(GroupTracking.lean GroupTracking Verify Verify.lean)
if grep -rnE '\b(sorry|admit|native_decide|axiom)\b' "${sources[@]}"; then
  echo "forbidden construct found" >&2
  exit 1
else
  test "$?" = 1
fi
provenance='([/]home/[^/]+/|[/]Users/[^/]+/|thr_[[:alnum:]]{8,}|\blp-[[:alnum:]]{4,}|@th[r]ead:)'
if grep -rnE "$provenance" "${sources[@]}" paper/*.tex README.md CITATION.cff lakefile.toml lake-manifest.json scripts .github; then
  echo "private provenance found" >&2
  exit 1
else
  test "$?" = 1
fi
# Only the parity evaluation map and its two lemmas use these identifiers.
# Compare each occurrence, including repeated uses on the same line.
grep -rinoE 'th[e] notes?\b|ou[r] note|th[e] reviewed note|[[:alnum:]_]*pr[o]be[[:alnum:]_]*' \
  "${sources[@]}" README.md paper/*.tex > "$tmp/references" || test "$?" = 1
diff -u - "$tmp/references" <<'EXPECTED'
GroupTracking/Contraction/Parity.lean:131:probe
GroupTracking/Contraction/Parity.lean:134:probe_onto
GroupTracking/Contraction/Parity.lean:135:probe
GroupTracking/Contraction/Parity.lean:143:probe
GroupTracking/Contraction/Parity.lean:146:uniform_probe
GroupTracking/Contraction/Parity.lean:149:probe_onto
GroupTracking/Contraction/Parity.lean:152:probe
GroupTracking/Contraction/Parity.lean:152:probe
GroupTracking/Contraction/Parity.lean:156:probe
GroupTracking/Contraction/Parity.lean:156:probe
GroupTracking/Contraction/Parity.lean:172:probe
GroupTracking/Contraction/Parity.lean:173:probe
GroupTracking/Contraction/Parity.lean:180:probe
GroupTracking/Contraction/Parity.lean:184:probe
GroupTracking/Contraction/Parity.lean:213:uniform_probe
EXPECTED
echo "check.sh: OK"
