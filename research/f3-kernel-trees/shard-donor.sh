#!/usr/bin/env bash
# shard-donor.sh TOOLS BASE WORK RAWJSON shard K N OUTTAR
# shard-donor.sh TOOLS BASE WORK RAWJSON gather SHARDDIR OUTTAR
#
# Splits one 16-label donor's kernel replay across runners. Each shard job
# prepares the donor exactly as replay-donor.sh does and compiles the Q/Root
# modules with index k mod n (Lean elaborates and kernel-checks each one).
# The gather job prepares the donor again, checks that every regenerated
# .lean file hashes the same as in each shard, restores the shard oleans,
# compiles All, audits <donor>.closed (standard axioms only), checks that the
# modules each shard imported hash the same as its own, and packs the donor
# directory exactly like replay-donor.sh.
set -euo pipefail
tools=$1 base=$2 work=$3 raw=$4 mode=$5; shift 5
: "${F3_MATHLIB:?F3_MATHLIB must point at the pinned Mathlib checkout}"
here=$(cd "$(dirname "$0")" && pwd)
name=$(basename "$raw" .json); donor="P${name#p_}"
kt="$tools/research/f3-kernel-trees"
python3 -I "$here/split-limits.py" "$kt/split.py"
python3 -I "$here/sharded-check.py" "$kt/check.sh" "$kt/check-sharded.sh"
run() {
  F3_WORK="$work" F3_BASE="$base" \
    F3_JOBS=${F3_JOBS:-2} TABLE_ROWS=24 F3_FAMILY_ROWS=128 F3_FAMILY_SHADOW=1 CH=350 G=4 \
    bash "$kt/check-sharded.sh" "$raw"
}
qmods() { grep -E '/(Q[0-9]+|Root)$' "$work/$donor/modules.txt"; }
case $mode in
  shard)
    k=$1 n=$2 out=$3
    [[ "$k" =~ ^[0-9]+$ && "$n" =~ ^[1-9][0-9]*$ && "$k" -lt "$n" ]]
    F3_SHARD=$k F3_SHARDS=$n run
    cd "$work"
    qmods | awk -v k="$k" -v n="$n" '(NR-1)%n==k' > shard-modules.txt
    : > shard-files.txt
    while read -r m; do test -s "$m.olean"; ls "$m".olean* >> shard-files.txt; done < shard-modules.txt
    find "$donor" -name '*.lean' | sort | xargs sha256sum > shard-lean.sha
    find "$donor" -name '*.olean' | sort | grep -vE '/(Q[0-9]+|Root|All)\.olean$' | xargs -r sha256sum > shard-pre.sha
    xargs sha256sum < shard-files.txt > shard-olean.sha
    printf 'donor=%s shard=%s of %s modules=%s\n' "$donor" "$k" "$n" "$(wc -l < shard-modules.txt)" | tee shard-info.txt
    tar -cf "$out" shard-info.txt shard-modules.txt shard-lean.sha shard-pre.sha shard-olean.sha -T shard-files.txt
    echo "packed shard $k of $n -> $out" ;;
  gather)
    dir=$(cd "$1" && pwd) out=$2
    hook=$(mktemp)
    cat > "$hook" <<HOOK
set -e
d="$dir"; donor="$donor"
: > "\$d/all-modules.txt"
for t in "\$d"/*.tar; do
  s="\$d/x-\$(basename "\$t" .tar)"; mkdir -p "\$s"; tar -C "\$s" -xf "\$t"
  sha256sum --strict --quiet -c "\$s/shard-lean.sha"
  (cd "\$s" && sha256sum --strict --quiet -c shard-olean.sha)
  awk '{print \$2}' "\$s/shard-olean.sha" | while read -r f; do cp "\$s/\$f" "\$f"; touch "\$f"; done
  cat "\$s/shard-modules.txt" >> "\$d/all-modules.txt"
done
grep -E '/(Q[0-9]+|Root)\$' "\$donor/modules.txt" | sort > "\$d/want.txt"
sort "\$d/all-modules.txt" > "\$d/got.txt"
cmp "\$d/want.txt" "\$d/got.txt" || { echo "shards do not cover each Q/Root module exactly once" >&2; exit 1; }
echo "restored \$(wc -l < "\$d/got.txt") Q/Root modules from \$(ls "\$d"/*.tar | wc -l) shards"
HOOK
    F3_HOOK="$hook" run
    test -s "$work/$donor/All.olean"
    python3 -I "$kt/audit.py" "$work" "$donor.closed"
    # every shard compiled against byte-identical prerequisite modules
    for s in "$dir"/x-*; do (cd "$work" && sha256sum --strict --quiet -c "$s/shard-pre.sha"); done
    (cd "$work" && sha256sum --strict -c --ignore-missing "$base/SHA256SUMS-olean.txt")
    tar -C "$work" -I "${F3_PACK:-zstd -T0 -3}" -cf "$out" "$donor"
    echo "packed $donor -> $out" ;;
  *) echo "unknown mode $mode" >&2; exit 2 ;;
esac
