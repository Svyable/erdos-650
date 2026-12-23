#!/usr/bin/env python3
"""usage: split-limits.py SPLIT_PY

Patch the donor tools' split.py (#131 head) so large donors elaborate.
Only the shape of two generated declarations changes; every statement the
checker relies on is the same, and each is still checked by the kernel.

- `subs` (one entry per subtree) is written as chunks subs0, subs1, ... of
  at most SUBS_CHUNK entries and `subs := subs0 ++ subs1 ++ ...`. One literal
  of 2206 entries ran out of 200000 heartbeats; one of about 20500 hit
  maxRecDepth 100000.
- `pieces : ∀ j < subs.length, ∃ d, pieceOK ... j d = true` is proved from
  chunk lemmas pieces0, pieces1, ... (each a match over at most PIECES_CHUNK
  cases) instead of one match over every piece. One match over about 3480
  cases ran out of 8000000 heartbeats.
"""
import sys
from pathlib import Path

HELPERS = r'''
SUBS_CHUNK = 500
PIECES_CHUNK = 100
HB = 'set_option maxHeartbeats 8000000 in\n'

def subs_chunks(subs):
    ent = [f'⟨[{",".join(blk(b) for b in P)}],{C}⟩' for P, C in subs]
    parts = [ent[i:i + SUBS_CHUNK] for i in range(0, len(ent), SUBS_CHUNK)] or [[]]
    out = ''.join(HB + f'def subs{k} : List St := [' + ',\n  '.join(c) + ']\n'
                  for k, c in enumerate(parts))
    return out + 'def subs : List St := ' + ' ++ '.join(f'subs{k}' for k in range(len(parts))) + '\n'

def pieces_block(n):
    C = PIECES_CHUNK
    K = max(1, -(-n // C))
    hd = 'pieceOK p vs vt A W F nf subs'
    out = []
    for k in range(K):
        m = max(0, min(C, n - C * k))
        cs = ''.join(f'    | {i}, _ => ⟨d{C*k+i}, ok{C*k+i}⟩\n' for i in range(m))
        out.append(HB + f'theorem pieces{k} : ∀ r < {m}, ∃ d, {hd} ({C} * {k} + r) d = true :=\n'
                   f'  fun r hr => match r, hr with\n{cs}    | _ + {m}, h => absurd h (by omega)\n')
    top = ''.join(f'  | {k}, _ => intro hr hlt; exact pieces{k} r (by omega)\n' for k in range(K))
    out.append(HB +
        f'theorem pieces : ∀ j < subs.length, ∃ d, {hd} j d = true := by\n'
        f'  rw [subs_len]\n  intro j hj\n'
        f'  have hlt : {C} * (j / {C}) + j % {C} < {n} := by rw [Nat.div_add_mod]; exact hj\n'
        f'  have hr : j % {C} < {C} := Nat.mod_lt _ (by decide)\n'
        f'  have hq : j / {C} < {K} := by omega\n'
        f'  rw [← Nat.div_add_mod j {C}]\n'
        f'  generalize j % {C} = r at hr hlt ⊢\n'
        f'  generalize j / {C} = q at hq hlt ⊢\n'
        f'  revert hr hlt\n'
        f'  match q, hq with\n{top}'
        f'  | _ + {K}, h => exact absurd h (by omega)\n')
    return ''.join(out)

'''

EDITS = [
    ("""        'def subs : List St := [' + ',\\n  '.join(f'⟨[{",".join(blk(b) for b in P)}],{C}⟩' for P,C in subs) + ']\\n'\n""",
     """        + subs_chunks(subs) +\n"""),
    ("""        f'theorem pieces : ∀ j < subs.length, ∃ d, pieceOK p vs vt A W F nf subs j d = true := by\\n'\n"""
     """        f'  rw [subs_len]\\n  exact fun j hj => match j, hj with\\n{cases}'\n"""
     """        f'    | _ + {len(pieces)}, h => absurd h (by omega)\\n'\n""",
     """        + pieces_block(len(pieces)) +\n"""),
    ("def main(path, outroot):\n", HELPERS.lstrip('\n') + "def main(path, outroot):\n"),
]

p = Path(sys.argv[1])
s = p.read_text()
if 'def pieces_block(' not in s:
    for old, new in EDITS:
        assert s.count(old) == 1, old
        s = s.replace(old, new)
    p.write_text(s)
print('split.py: subs and pieces are written in chunks')
