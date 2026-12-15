# Divisible rectangle deficit: long-menu reduction for open 3N windows

New branch pinned to d7e721f14d73f4dca28fb7f9f89c86114b9e9b52 (the ordered-reflection branch, #39). Imports the actual Window, cutEdges, cut_gap_inj, cut_card and actual_geometry definitions from Regular.lean, not an abstract replacement. All claims are mathematical candidates until exact-head replay passes.

For a label a and marks L,M,R in the half-open first two bands and open final band, let X,Y,Z be their a-divisible subsets. Every occupied first-cut cell in X×Y has gap b in S and a|b. If w is the last multiple of a at/below the first cut c, map b to w+a-b. Because a≤b≤N, this is a distinct a-multiple in (c-N,c], hence in X. The cut-gap injection is inherited only via the actual imported theorem. Thus E∩(X×Y) has at most |X| cells. Counting the union gives

    |E|+|X||Y| <= |L||M|+|X|.

Equality means E ∪ (X×Y) = L×M. The second cut gives the analogous inequality with Y,Z.

If a has t+1 middle multiples, their span forces t*a<N, hence at least t multiples in each outer band (strict final endpoint). This yields

    |S|+t^2 <= |L||M|,
    |S|+(t+1)(t-1) <= |M||R|.

At fourteen labels and at most thirteen marks, erase N if present (or simply erase N unconditionally). At least thirteen labels remain and the same G is still closed under them. A four-middle menu forces 3a<N, so a is not erased. The inequalities give 22<=lm and 21<=mr, impossible when l+m+r<=13. This handles aligned and regular windows; no need to assume the already-verified thirteen theorem.

There is a second, propagating restriction: in a regular window with lm<=|S|+4 and l>=3, a three-middle menu forces |X|=2, |Y|=3 and equality in the first cut. N<3a because the left half-open band has only two a-multiples. Some w in L is not a-divisible; every cell from w to the three a-middle marks must be occupied. The first/last gaps differ by at least 2a and both are labels <=N; the smaller b is <=N-2a<N/3. Its left and middle a-replaced subsets each contain at least three b-multiples. The same rectangle budget for b charges at least six missing cells, contradiction. In particular (3,6,4) at 14 labels cannot have a three-middle menu. This also eliminates >=3 middle terms whenever the first-cut deficit is <=4 with >=3 left marks.

No general f3(14)=14 theorem: remaining actual menus with <=3 middle terms (and <=2 in the tight first-cut profiles), all other rank/chain constraints, and their formal completeness still need to be composed. The reflection of a half-open band must account for interior cut anchors; no automatic symmetric profile exclusion is claimed.

No historical priority claim, no Palomar or upstream action. Independent Python checks are finite controls only. Lean CI pins 4.33.1 / Mathlib 0df444a, builds parent modules and audits all eleven named declarations.

## Sharpness and independent controls

A regular actual window N=4,k=0,S={2,3} has left marks {2,3,4}, middle marks {6,8}, and first-cut deficit four; the label 2 has exactly two middle marks. The superficially stronger deficit-five version is false: N=10,k=21,S={4,6,8,10} has L={24,28,30}, M={32,36,40}, R={42,44,48,50}; its first-cut deficit is five and label 4 owns all three middle marks. Neither is a Hall-deficient window. This fixes the exact boundary of the local propagation statement. An independent JS replay (N<=32, starts 0..2N, deterministic sampled families) passed 5748 actual windows, 201959 menu inequalities, 124515 long-menu controls and 4178 saturated rectangles; the separately committed Python checker is broader. A local small-family search found 1564 actual tight-cut controls and the stated deficit-five falsifier. Finite controls are not a proof of the universal statement.
