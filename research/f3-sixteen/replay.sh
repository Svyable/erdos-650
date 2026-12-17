#!/usr/bin/env bash
set -euo pipefail
m="$PWD/mathlib"
test "$(git -C "$m" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git -C counter rev-parse HEAD)" = 3acb8b6f055d35bfe391f93efc6a95daa966e903
export ELAN_TOOLCHAIN="$(cat "$m/lean-toolchain")"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp research/f3-fourteen-middle3/{WindowBudget,OffGrid,PacketRanks,PacketRules,PacketClosure,PacketWindow}.lean "$w/"
cp counter/research/f3-crt-counterexample/{PinnedDefinitions,ThreePools,ApexAdapter,GadgetCRT,FinalGadgets}.lean "$w/"
cp research/f3-sixteen/*.lean "$w/"
cd "$w"
export LEAN_PATH="$w:$m/.lake/build/lib/lean"
for d in "$m"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$d"; done
if grep -En '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' *.lean; then exit 1; fi
mods=(WindowBudget OffGrid PacketRanks PacketRules PacketClosure PacketWindow Cut Charge Grid Wide Reduction PinnedDefinitions ThreePools ApexAdapter GadgetCRT FinalGadgets Apex Barrier)
failure=0
for mod in "${mods[@]}"; do
  echo "Checking $mod"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a audit.log || failure=1
done
test "$failure" = 0
python3 - <<'PY'
import pathlib,re
log=pathlib.Path('audit.log').read_text()
names=[l.split()[-1] for f in ['Cut','Barrier','Grid','Charge','Wide','Reduction','Apex'] for l in pathlib.Path(f+'.lean').read_text().splitlines() if l.startswith('#print axioms')]
assert len(names)==25
for name in names+['Erdos650Three.f3_seventeen_lt']:
    m=re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
    assert m and set(m[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},name
print('Axiom audit passed',names)
PY
for mod in "${mods[@]}"; do leanchecker "$mod"; done
echo 'SIXTEEN_REPLAY_PASS'
