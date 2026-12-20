#!/usr/bin/env bash
# Run from the repository root using the pinned Linux toolchain.
set -euo pipefail

lake build
lake test
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v GpsRollover
lake env leanchecker-paranoid -v GpsRollover

# Exercise the actual command-line parser, including values that would wrap.
decoder=.lake/build/bin/gpsweek
check_result() {
  local expected="$1" actual
  shift
  actual=$("$decoder" "$@")
  if [[ "$actual" != "$expected" ]]; then
    printf 'For %s, expected "%s" and got "%s"\n' "$*" "$expected" "$actual" >&2
    return 1
  fi
}
check_invalid() {
  local status=0
  "$decoder" "$@" >/dev/null 2>&1 || status=$?
  if [[ "$status" -ne 2 ]]; then
    printf 'Expected exit 2 for %s, got %s\n' "$*" "$status" >&2
    return 1
  fi
}
check_result 'unique 2048' lnav 0 near 2047 1
check_result 'unique 2047' lnav 1023 near 2048 1
check_result 'no match' lnav 0 near 1536 511
check_result 'ambiguous 1024 2048' lnav 0 near 1536 512
check_result 'unique 8192' cnav 0 window 8191 8193
check_result 'ambiguous 0 8192' cnav 0 window 0 16384
check_invalid lnav 1024 near 0 1
check_invalid cnav 8192 near 0 1
check_invalid lnav -1 near 0 1
check_invalid cnav 0 window 2 1
check_invalid lnav 0 near 10
check_invalid unknown 0 near 0 0
echo 'CLI checks passed.'

# Export the named theorems and their transitive dependencies, without the CLI.
work=$(mktemp -d .lake/gps-check.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
mapfile -t roots < <(awk '/^theorem / {print "GpsRollover." $2}' GpsRollover.lean)
test "${#roots[@]}" -gt 0
printf 'Checking %d theorems and their dependencies.\n' "${#roots[@]}"
lake env leanexport GpsRollover -- "${roots[@]}" > "$work/proofs.jsonl"
lake env con-ron --verified "$work/proofs.jsonl"
lake env con-leche --verified "$work/proofs.jsonl"
cat > "$work/nanoda.json" <<JSON
{
  "export_file_path": "$work/proofs.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": [],
  "print_success_message": true
}
JSON
lake env nanoda_bin "$work/nanoda.json"
