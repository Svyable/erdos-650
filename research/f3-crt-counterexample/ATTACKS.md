# Ten open-3N attacks: disposition

The target after the 17-label witness is the first failure (14–17, with
the previously certified through-13 lower range), not uniform perfect matching.

| Route | What survived or failed |
|---|---|
| 1. Conserved cut labels | The same set of labels crosses both cuts, hence the gap inventories agree. This is not a realizability criterion: the independent cuts at 10 and 20 with labels 8 and 9 can be matched to the same middle marks {16,18}, yet the resulting same-label displacements +2 and −2 are impossible. |
| 2. Signed AP rows | Exact integer row elimination rejects the regular relaxed packets (4,4,5), (3,5,5) and (4,5,4) in the tested packet model. Counts: 14,776; 83,391; 3,422,421. An adapter from the as-yet unhandled actual windows is still needed; these are not universal profile exclusions in this package. |
| 3. Minimal Hall dual | If S is inclusion-minimal deficient then \|Γ(S)\|=\|S\|−1, and for every nonempty T⊆Γ(S), at least \|T\|+1 labels touch T. Delete the owners of T and apply Hall to the complement. The 17-label witness has this property by independent matching replay under any single-label deletion. |
| 4. LCM overlap | If N/2<a<b≤N share two marks, their reduced ratio b:a lies in {3:2,4:3,5:3,5:4}. If both menus have at most four marks, only 3:2 remains. Such double-ownership edges themselves form a matching, because a label cannot have both a valid 2/3 partner and a valid 3/2 partner in that range. Window (8,26), labels 4 and 6, attains the two shared marks. |
| 5. Remainder coupling | Across cuts c and c+N, same-label residuals satisfy r'≡r+N mod a. The two adjacent middle endpoints differ by a(floor((N+r)/a)−1). For a>N/2 the endpoints either coincide or are exactly one step apart. The independently realizable but jointly impossible two-cut test in (1) falsifies the uncoupled criterion. |
| 6. Tight-slice contraction | In a minimal failing family any proper tight label slice reserves its entire neighbor set. Deleting the slice and its reserved marks preserves minimal deficiency in the residual menus. For a prime p and a p-free residual label, one nonzero residue class maps by CRT to a genuine shortened window, but the whole residual is a union of classes, not a single shorter window. |
| 7. Sliding | An integer slide removes and adds at most one mark, so matching rank changes by at most one. The original VLT 2N rectangle can retain its deficiency for an entire block of consecutive starts, so a local slide rule does not force a repair. |
| 8. Primitive reduction | Since each label has at least two consecutive multiples, gcd(all marks)=gcd(all labels). Scaling out this gcd preserves strict endpoints and divisibility, but cannot eliminate the primitive CRT witness: its labels are pairwise coprime. |
| 9. Reverse the construction | The VLT rectangle has pairwise distinct third multiples at 3N. Replacing the rectangle by a set of pairs with distinct codes 2w+v but compressed w,v,w+v pools gives the explicit 17/16 witness and a general arbitrary-kit transport. |
| 10. Local motif certificates | A signed combination of progression rows forcing a nonzero nonnegative gap combination, or forcing equality of two distinct used gaps, certifies a contradiction. Real CRT windows satisfy all valid local motifs, so this mechanism cannot prove uniform perfect matching. It remains a way to certify exclusions for 14–16. |

The calculations and general constraints do not determine f3(14), f3(15)
or f3(16). A special boundary shortcut is also ruled out for the
three-multiple-only model: when a=N has just the two marks x+N,x+2N,
any other label sharing either mark has at least four multiples in the
window. Minimal Hall deficiency would require those other owners.
