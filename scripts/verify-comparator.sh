#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "${1:-}" in
  "") config=comparators/comparator.json ;;
  --independent) config=comparators/lean4lean.json ;;
  --paranoid) config=comparators/comparator.json ;;
  *) echo "Usage: $0 [--independent|--paranoid]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/run.XXXXXX)
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"' EXIT
run() {
  local name=$1 status=0
  shift
  printf '%q ' "$@" > "$logs/$name.command"
  printf '\n' >> "$logs/$name.command"
  "$@" > "$logs/$name.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$name" "$status" | tee -a "$logs/status.tsv"
  tail -n 10 "$logs/$name.log"
  return "$status"
}
echo "Verification evidence: $logs"
check_environment() {
  [[ $(uname -s) == Linux ]] || { echo 'Linux is required.' >&2; return 2; }
  python3 -c 'import sys; print(sys.version); sys.exit(0 if sys.version_info >= (3,11) else 2)'
}
check_toolchain() {
  cat lean-toolchain
  lean --version
  [[ $(cat lean-toolchain) == leanprover/lean4:v4.35.0 ]] || return 2
  [[ $(lean --version) == *"commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc,"* ]] || return 2
}
run environment check_environment
run source-snapshot python3 verification/check.py
run source-record cp verification/source.json "$logs/source.json"
run toolchain check_toolchain
run sandbox-availability command -v bwrap
export COMPARATOR_BWRAP
COMPARATOR_BWRAP=$(command -v bwrap)
run sandbox "$COMPARATOR_BWRAP" --unshare-all --ro-bind / / --dev /dev --proc /proc -- /bin/true
extra=()
[[ ${1:-} != --paranoid ]] || extra=(--paranoid)
run comparator timeout "${COMPARATOR_TIMEOUT:-90m}" lake comparator --config "$config" "${extra[@]}"
run production-build lake build
run statement-and-axiom-check lake env lean verification/Check.lean
run axiom-policy python3 verification/check.py --axiom-log "$logs/statement-and-axiom-check.log"
