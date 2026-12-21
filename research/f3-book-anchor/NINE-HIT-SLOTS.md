# Nine hits: a Book-proof cut

Target: a structural reduction in the open 3N variant for deficient families of at most sixteen selected labels, not a new proof of first failure at 17.

For a deficient family with a nine-hit anchor, at most six marks lie off the anchor. The two counts of Sven Hardy Benson's upper/lower-bound pincer are:

* **Lower:** with u marks off the nine anchor marks, deficiency needs at least 10 + u selected labels.
* **Upper:** count the small set of commensurate labels and the possible two-hit endpoint exception separately. Charge every remaining label to a pair of off-anchor marks; its gap determines the step uniquely. Then count eligible pairs, not all pairs.

The off-seam slot budget is six, not five: the step 3d can occur off seam. The regular 3:2 row gives three equally spaced fixed marks. A charge touching one of them must be short, and no free mark can have short edges to all three. With three free marks this gives at most six cross edges and three free-free edges. The kernel-checked `regular_selected_charge_cap` gives nine charges, hence at most fifteen labels from six slots plus nine charges. On the seam the slot budget drops to five, or four without the 5:2 slot; 5:2 forces additional fixed marks when present.

The charge selection, graph count, regular nine-edge cap, window width and starts, and slot budgets are verified as named Lean declarations. The remaining dispatcher must start from the full window and compose these results, including the two-fixed and 5:2 seam branches and the real-to-integer endpoint adapter. This is not yet unconditional nine-hit exclusion or a proof of the all-short-row regime.

For the three-fixed seam, `seam_selected_charge_cap` derives the good/bad partition from actual incidence. Fully adjacent free marks cannot charge each other. The cap is ten charges, so five slots still supply at most fifteen labels (`seam_three_fixed_ledger`). The full-window dispatcher must still extract and classify its fixed marks.
