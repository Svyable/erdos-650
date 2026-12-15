# Order rigidity at eleven AP coordinate slots

Written unconditional finite argument; Lean source candidate until exact-head compilation/audit.
Stacks on #17 at a3caf0bb76ec4dba8813a83286700ab7b1ec87bf, which has a certified local bound 9. No proof status inherited. We retain its exact actual-good model and the same open-3N statement. Main repository has a different, older Lean pin: research replay explicitly uses Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.

## New theorem (written)
Let X,Y,Z be finite integer sets, total cardinal <=11. Let P be a set of pairs in X x Y with 2y-x in Z, and suppose y-x is injective on P. Then |P|<=8.

Each pair projection is injective. If |P|>=9, the only cardinal patterns are (3,4,4) and permutations, or two size-three sets with the third of size at most five.
- Balanced endpoint grid with 3 rows, 4 columns, 4 sum labels: the parent's two-row capacity forces three rows each of size three. Their missing columns u,v,w are distinct by the full-rectangle bound. Let t be the fourth column. Every pair of rows shares a full 2x2 rectangle, whose four sums exhaust C (a sum collision gives a difference collision on crossed cells). Sort rows a<b<c, with missing columns respectively u,v,w. The common minima for (a,b) and (a,c) imply min(t,w)=min(t,v); hence t<=v, since w!=v. The common maxima for (a,c) and (b,c) imply max(t,v)=max(t,u); hence t>=v, since v!=u. This forces t=v, impossible.
- Balanced endpoint grid with 4 rows, 4 columns, 3 sum labels: row caps force degrees (3,2,2,2). Any two rows share at most one column (a full 2x2 would use four sums). Thus the other three rows each contain the missing column t of the three-cell row a, and exactly one distinct column u,v,w from row a. If those rows are b,c,d, then a+{u,v,w}=t+{b,c,d}=C. Put R={b-a,c-a,d-a}. The three offsets u-t,v-t,w-t form a permutation of R, and the three matched sums lie in R. A three-element set of distinct nonzero integers R permitting a permutation sigma with r+sigma(r) in R for all r must contain an opposite pair. Proof: if all signs agree the extreme cannot be matched; by negating/reordering write r<0<s<t'. The largest positive t' must be paired with r. If r pairs with s, the remaining s pairs with t', impossible. Thus r and t' swap, s pairs with itself, 2s=t', r+t'=s, so r=-s. An opposite pair gives identical differences between a cell of the three-cell row and a cell of the missing column, contradiction.
- Unbalanced full endpoint 3x3: all nine sums must be distinct, exceeding five. Full left-midpoint 3x3: with x0<x1<x2, y0<y1<y2, the five increasing values 2*y0-x2, 2*y0-x1, 2*y0-x0, 2*y1-x0, 2*y2-x0 exhaust Z. The intermediate value 2*y1-x1 must equal 2*y0-x0. A second increasing path through 2*y1-x1 forces 2*y2-x1=2*y1-x0. Then y2-y0=x1-x0, a repeated gap. Full midpoint-right follows by reflecting AP coordinates.

The bound is sharp in the abstract model: endpoint sets A={0,1,2}, B={0,1,4,5}, sum set C={1,2,5,6}, selected pairs {(0,1),(0,5),(1,0),(1,1),(1,4),(1,5),(2,0),(2,4)}. Eight distinct differences. Multiply endpoints by 2 and take midpoints C to obtain eight APs; shifting the right endpoints and midpoints appropriately makes all steps positive without changing injectivity.

## Same actual endpoint bridge
The candidate adapter applies the parent's actual good_model to give t<=8. In the aligned case the parent still supplies t<=6. The identity P+2t+4r+h=60, with r,h<=1, then yields P>=43 in BOTH cases for any twelve-label family with at most eleven neighbors. The previous regular bound was 41. Thus a uniform bound P<=42 on every actual Hall obstruction would close the twelve-label case. This latter assertion remains unproved; f3(12) is not claimed. The integer-grid result is independent of bounded coordinate enumeration.

## Controls and verification boundary
The exact independent Python test was run locally in ordinary and optimized mode:
462164 restricted-grid inventories; maxima eight in all three tested shapes; 12144 additive permutations; 27225 path cases. Both runs agree. Checker SHA256 33898e71c9f4b74f6fc74c4f7f41798668e90b0932d9e35742f49afe709426f2. Finite tests are not the proof. Fifteen named new Lean audits configured, with parents freshly rebuilt. No local compiler in this chat environment. Only successful exact-head CI can certify source; no theorem priority, merge, Palomar or external submission.

Reproduce: F3_ELEVEN_MATHLIB=/absolute/path/to/pinned/mathlib bash research/f3-order-rigidity/replay.sh
