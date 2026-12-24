#!/usr/bin/env bash
set -euo pipefail
LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "${HOME}/.elan/bin/lean")}"
PYTHON_BIN="${PYTHON_BIN:-$(command -v python3)}"
ROOT="$(cd "$(dirname "$0")" && pwd)"
TMP_OLEAN="$(mktemp -d)"
trap 'rm -rf "$TMP_OLEAN"' EXIT

echo "[0/5] Checking archive integrity (SHA256SUMS.txt) ..."
if [ ! -s "$ROOT/SHA256SUMS.txt" ]; then
  echo "ERROR: SHA256SUMS.txt missing or empty" >&2
  exit 1
fi
"$PYTHON_BIN" - "$ROOT/SHA256SUMS.txt" << 'PYCHK'
import sys
expected = {
    "LICENSE",
    "README.md",
    "spec_check.lean",
    "verify.sh",
    "lean/wielandt_equality.lean",
    "lean/wielandt_proper_scc.lean",
    "lean/wielandt_classification.lean",
    "lean/spohn_archimedean.lean",
}
seen = set()
with open(sys.argv[1], encoding="utf-8") as f:
    for line in f:
        parts = line.strip().split(None, 1)
        if len(parts) == 2:
            seen.add(parts[1].lstrip("*"))
missing = sorted(expected - seen)
if missing:
    print(f"ERROR: SHA256SUMS.txt missing required entries: {missing}", file=sys.stderr)
    sys.exit(1)
PYCHK
(cd "$ROOT" && sha256sum -c SHA256SUMS.txt)

run_lean() {
  local label="$1"
  shift
  local out rc=0
  out="$("$@" 2>&1)" || rc=$?
  printf '%s\n' "$out"
  if [ "$rc" -ne 0 ]; then
    echo "ERROR: Lean failed ($rc) on $label" >&2
    exit "$rc"
  fi
  if printf '%s\n' "$out" | grep -qE 'sorryAx|declaration uses [^[:alnum:]]sorry[^[:alnum:]]'; then
    echo "ERROR: sorry/sorryAx detected in $label" >&2
    exit 1
  fi
  LAST_OUT="$out"
}

echo "[1/5] Compiling lean/spohn_archimedean.lean ..."
run_lean "lean/spohn_archimedean.lean" "$LEAN_BIN" -j 1 -o "$TMP_OLEAN/SpohnArch.olean" "$ROOT/lean/spohn_archimedean.lean"

echo "[2/5] Compiling lean/wielandt_equality.lean ..."
run_lean "lean/wielandt_equality.lean" "$LEAN_BIN" -j 1 -o "$TMP_OLEAN/WielandtEquality.olean" "$ROOT/lean/wielandt_equality.lean"

echo "[3/5] Compiling lean/wielandt_proper_scc.lean ..."
run_lean "lean/wielandt_proper_scc.lean" "$LEAN_BIN" -j 1 -o "$TMP_OLEAN/WielandtProperSCC.olean" "$ROOT/lean/wielandt_proper_scc.lean"

echo "[4/5] Compiling lean/wielandt_classification.lean ..."
run_lean "lean/wielandt_classification.lean" env LEAN_PATH="$TMP_OLEAN" "$LEAN_BIN" -j 1 -o "$TMP_OLEAN/WielandtClassification.olean" "$ROOT/lean/wielandt_classification.lean"

echo "[5/5] Checking canonical statements and axiom whitelist (spec_check.lean) ..."
run_lean "spec_check.lean" env LEAN_PATH="$TMP_OLEAN" "$LEAN_BIN" -j 1 "$ROOT/spec_check.lean"
OUT5="$LAST_OUT"

"$PYTHON_BIN" - "$OUT5" << 'PYEOF'
import re, sys

out = sys.argv[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "SpohnArch.global_finite_conv_necessary",
    "SpohnArch.global_finite_conv_sufficient_arch",
    "SpohnArch.global_finite_conv_iff_arch",
    "SpohnArch.global_finite_conv_iff_uniform",
    "SpohnArch.global_finite_conv_iff_nat",
    "SpohnArch.global_finite_conv_iff_qnonneg",
    "SpohnArch.lexNat_not_arch",
    "SpohnArch.T_nonarch_three_conds",
    "SpohnArch.T_nonarch_not_global_conv",
    "WielandtEquality.wielandt_primitive_upper",
    "WielandtEquality.W_bool_no_walk_sq",
    "WielandtEquality.W_bool_walk_sq_of_ne_0_0",
    "WielandtEquality.wielandt_equality_iso",
    "WielandtProperSCC.avoids_C_walk_weight_ge",
    "WielandtProperSCC.proper_scc_upper_arith",
    "WielandtProperSCC.proper_scc_converged_at_sq",
    "WielandtProperSCC.six_ext2_distinct",
    "WielandtProperSCC.Ext2_C1_not_conv_1",
    "WielandtProperSCC.Ext2_C1_conv_2",
    "WielandtClassification.tropical_wielandt_classification",
}

seen = set()
errors = []
for m in re.finditer(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.M | re.S):
    thm = m.group(1)
    axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
    seen.add(thm)
    bad = [a for a in axs if a not in ALLOWED]
    if bad:
        errors.append(f"{thm}: disallowed axioms {bad}")
for m in re.finditer(r"^'([^']+)' does not depend on any axioms$", out, re.M):
    seen.add(m.group(1))

missing = sorted(EXPECTED - seen)
if missing:
    errors.append(f"missing #print axioms output for: {missing}")
if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    sys.exit(1)
print(f"AXIOM WHITELIST & CANONICAL SPEC CHECK PASSED: {len(EXPECTED)}/20 theorems verified")
PYEOF

echo "ALL 8 FILES INTEGRITY-VERIFIED + 4 LEAN 4 CORE FILES + 20 CANONICAL SPECS VERIFIED: RC=0, 0 sorry, standard axioms only"
