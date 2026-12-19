# Equal-step shadows on the open-3N replay stack

Status: two Lean lemmas and an exact diagnostic on archived trees. No additional
profile is discharged by this change; no coverage or first-failure claim.

**Lean:** `PacketSixteen.Model.reject_commonMidpoint` transfers a two-midpoint
identity to any actual packet that contains the four named rows. It uses the
packet's distinct-step property only at the end. The two source triples
give `a + e = 2c = b + d`, so `d - a = e - b`. If the two crossed
step rows are distinct, a realized packet is impossible. The integer
identity touches only five marks, although establishing membership of the
four full rows can require additional marks. No window-frame hypothesis is
used beyond those already present in the ambient model.

**Audit:** Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
`-DwarningAsError=true`. The arithmetic identity has `propext, Quot.sound`;
the model adapter adds `Classical.choice`. No admissions.

**Census:** Run from `research/f3-kernel-trees`:

```sh
python3 -O gap-shadow-census.py replay/p_15*.json.gz replay/pending/p_15*.json.gz
```

The census decodes original tag-4 certificates, requires exact coordinate
cancellation, and compares their weighted rows after order-preserving
reindexing. Across 11 saved trees it checked 10,874 equal-step leaves and
found 56 normalized identities recurring in multiple profiles. The five-mark
identity occurs in `P15_3_9_0` and `P15_4_9_0`; one seven-mark identity
appears in six profiles. These are counts of arithmetic identities, not a
count of reusable full fixtures. A shared key is not evidence for deleting
a whole tree or for checking an unseen packet. Saved trees under
`pending/` are search inputs, not coverage proofs.

**Next:** Store the four actual row witnesses for two runs of the five-mark
identity. Switch the generator to test this pattern before LP only after
the verifier has a proved leaf adapter, then measure both tree coverage
and the number of replayed certificates. Keep the current exact-head
replay and dispatcher unchanged meanwhile.
