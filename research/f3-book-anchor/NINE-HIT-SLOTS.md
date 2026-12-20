# Nine hits: a Book-proof cut

The published claim targeted here is only a structural reduction for the open 3N variant at up to sixteen selected labels, not a new proof of the first failure at 17.

Start with a deficient family of q distinct selected labels and fewer than q marked hits. Suppose an anchor step d has exactly nine in-window multiples. The window lemmas force all other selected steps to be at least d and prove 3N ≤ 10d. At most six marks are off the anchor, since q ≤ 16. The rest of the argument compares two counts of the same labels.

* **Lower count:** if u marks are off the nine anchor marks, a deficient family must have at least 10 + u labels.
* **Upper count:** there are at most five steps commensurate with the anchor, and a row with fewer than three hits is possible only at the aligned endpoint, with step N. Every other label gives a pair of distinct off-anchor marks that determines its step. Counting how those pairs meet fixed 3:2 or 5:2 marks is the intended gain over the unrestricted pair count.

The off-seam budget is six, not five: step 3d can occur off seam. For the regular 3:2 triple no free mark can be joined to every fixed mark by an admissible charge, so there are at most six cross edges and three inside edges. Then 6 + 6 + 3 < 16 when six off-anchor marks are present; the smaller mark counts use the ordinary pair cap. On the 3d = N seam, the two-hit exception itself is commensurate; the slot cap is five, or four when the 5:2 slot is absent. The 5:2 row forces further fixed marks if present.

**What still needs Lean:** build one graph of ordered off-anchor pairs from the actual marks; prove that each required step is charged to an eligible edge, injectively; derive the graph's cross/inside counts from the verified geometric cases; then invoke the ledger. Width, starts, and slot bounds are separate proved pieces; none implicitly assumes this graph transfer. The real-to-integer endpoint adapter must also be supplied when importing the cut into the original real-start statement. Nine hits is only one slice; the all-short-row regime is not settled here.

The two-count organization follows Sven Hardy Benson's upper/lower-bound pincer framing.
