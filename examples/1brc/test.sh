#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
bin=./zig-out/bin/1brc
fail=0
for input in data/samples/*.txt data/measurements-*.txt data/nietras/measurements-*.txt; do
  [ -f "$input" ] || continue
  expected="${input%.txt}.out"
  [ -f "$expected" ] || continue
  if echo "$input" | "$bin" | cmp -s - "$expected"; then
    echo "PASS $input"
  else
    echo "FAIL $input"
    fail=1
  fi
done
exit $fail
