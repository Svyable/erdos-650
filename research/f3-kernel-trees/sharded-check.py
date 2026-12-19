#!/usr/bin/env python3
"""sharded-check.py CHECK_SH OUT

Writes a copy of the #131 tools' check.sh that can compile one shard of a
donor's Q/Root modules, or reuse shard outputs. Build orchestration only:
no Lean source and no audit list is touched.

  F3_SHARDS=n F3_SHARD=k  compile only Q/Root modules whose index in
                          modules.txt is k mod n, then stop before All.
  F3_HOOK=file            sourced in the work directory after preparation
                          and before any compile (the gather step uses it
                          to verify and restore shard oleans).
"""
import sys

src, out = sys.argv[1], sys.argv[2]
s = open(src).read()
EDITS = [
    ('cd "$w"\n',
     'cd "$w"\n'
     "shard_filter() { if [ -n \"${F3_SHARDS:-}\" ]; then awk -v k=\"$F3_SHARD\" -v n=\"$F3_SHARDS\" '(NR-1)%n==k'; else cat; fi; }\n"
     'if [ -n "${F3_HOOK:-}" ]; then source "$F3_HOOK"; fi\n'),
    ("  for p in $profiles; do grep -E '/(Q[0-9]+|Root)$' \"$p/modules.txt\"; done | \\\n",
     "  for p in $profiles; do grep -E '/(Q[0-9]+|Root)$' \"$p/modules.txt\"; done | shard_filter | \\\n"),
    ("  printf '%s\\n' $profiles | sed 's|$|/All|'",
     "  if [ -n \"${F3_SHARDS:-}\" ]; then echo \"shard $F3_SHARD of $F3_SHARDS compiled\"; exit 0; fi\n"
     "  printf '%s\\n' $profiles | sed 's|$|/All|'"),
]
for old, new in EDITS:
    if s.count(old) != 1:
        sys.exit(f'sharded-check.py: expected one match for {old[:60]!r}')
    s = s.replace(old, new)
open(out, 'w').write(s)
print('sharded-check.py: wrote', out)
