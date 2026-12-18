#!/usr/bin/env bash
# Replay for research/f3-cut-battery: exact oracle on real windows, controls,
# and measured coverage-tree counts with and without the divisibility cut.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
cd "$w"
g++ -std=c++17 -O3 -o cut_tree "$src/cut_tree.cpp"
g++ -std=c++17 -O2 -I"$src" -o oracle "$src/oracle.cpp"
g++ -std=c++17 -O2 -DRANKS=16 -I"$src" -o oracle16 "$src/oracle.cpp"
python3 "$src/gen.py" 1 50000 15 objs.txt
python3 "$src/gen.py" controls controls.txt
./oracle objs.txt | tee oracle.log
./oracle16 controls.txt ctrl | tee controls.log
if grep -q FAIL oracle.log controls.log; then echo ORACLE_FAIL; exit 1; fi
tot(){ ./cut_tree --14 --outer --signs "$@" 2>/dev/null | awk '/own=/{n+=$8} END{print n}'; }
test "$(tot)" = 1001420
test "$(tot --crt)" = 885228
test "$(./cut_tree --15 --outer --signs --profile 15 5 9 0 --survive --leafspan 2>/dev/null | grep -c '^SURV')" = 3
test "$(./cut_tree --15 --outer --signs --profile 15 5 9 0 --survive --leafspan --crt 2>/dev/null | grep -c '^SURV' || true)" = 0
echo CUT_BATTERY_EXIT=0
