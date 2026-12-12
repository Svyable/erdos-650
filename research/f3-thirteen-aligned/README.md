# Thirteen labels: saturated strict cuts and deficit reflection

## Status and exact target
The parent #29 at 238aebf3b62dcb67d0d4ecaaddbc89d00a9b4a8a proves the canonical open-3N f3(m)=m for m≤12, with green exact-head CI. The original 2N problem is separate. This follow-up proves the aligned thirteen-label case unconditionally and reduces the full thirteen-label theorem to four actual regular strip profiles. It does NOT assert f3(13)=13 unconditionally.

All theorems retain the parent's Window S G k N: S is a finite set of integer labels in (0,N], G lies strictly in (k,k+3N), and G contains every multiple of each label in that interval. The actual union is one such G; no free graph may substitute for it.

## New saturation mechanism
FullCut says every pair of distances (u,v) strictly between zero and N with c-u,c+v∈G is the actual strict slot of a label in S.erase N. Equality in the strict-cut cardinal bound proves this property by injectivity and image saturation.

Suppose a label a<N/2 divides the cut c. Both asymmetric slots (a,2a),(2a,a) are present in the full rectangle. Exactly one can be its assigned slot. Occupancy of the other requires an ordinary label b=3a<N with c%b nonzero: no other dividing label can have that asymmetric slot. But c±3a are also multiples of a in the open sides. Occupancy of (3a,3a) would require a label dividing c by 3a, whether its slot is ordinary (label 6a) or symmetric (label 3a). Contradiction. Thus only ordinary cells with label u+v<N and large symmetric cells u=v≥N/2 remain.

With saturated cuts at c=k+N and d=k+2N, take the least middle point t. A right point z has an ordinary predecessor 2t-z in the strict left third except possibly one point. A symmetric second-cut slot is possible only for z=2d-t and 2t≤c+d; a predecessor hitting c requires z=2t-c and 2t>c+d. Define badRight by this mutually exclusive split. For every other z, set w=2t-z. Fullness of the first cut sends each middle y except possibly y=2c-w to the actual right point 2y-w. This map is injective. Thus m≤r+1 when r≥2; if m=r+1 then every good z is min(R), so r≤2. In particular r≥3 implies m≤r.

For an aligned thirteen-label obstruction, the two internal boundary anchors belong to G. Deleting them leaves l+m+r≤10. The strict-cut injection of the twelve non-N labels gives lm,mr≥12. Exactly (2,6,2) or (3,4,3) remain, both saturated. The reflection bound contradicts both. This proves aligned_thirteen for all integer k,N satisfying the stated alignment and all actual Window sets.

## New regular deficit mechanism
For any parent Geometry with nonempty L and a right edge (t,z), its predecessor lies in L or M. There exists u∈L with u≤2t-z (take that predecessor if in L, or any left point if in M). For each y∈M with y≥t and (u,y)∈E, its successor 2y-u≥z belongs to R. The injective image has at most |R| points. The missing cells in row u are at most the global deficit D=|L||M|-|E|. Hence

    |{y∈M : y≥t}| ≤ |R|+D.
    |F| ≤ (|R|+D)|R|.

The dual bound follows from a certified reversal of the entire Geometry by negating coordinates and swapping cuts. Neither bound assumes full rectangles or that a predecessor always lands in L.

In a regular deficient 13-label window, the 12 theorem on a subset forces |G|=12 exactly. Both cut sizes are 13. Combining the new bounds with the parent's extreme_capacity eliminates (2,7,3) and (3,7,2). The finite profile classifier uses kernel decide over Fin 13, and the actual adapter proves every genuine obstruction has one of precisely these surviving *necessary* profiles:

    (3,5,4), (3,6,3), (4,4,4), (4,5,3).

No existence of actual obstructions in these profiles is asserted.

RegularResidual quantifies exclusion of those four actual regular Window profiles at S.card=13, G.card=12. thirteen_windows_iff_residual is an exact equivalence on integer windows. f3_thirteen_of_residual then proves the canonical real-window statement under precisely RegularResidual, using the parent's floor transport and Hall assembly. The hypothesis remains unproved. The new conditional wrapper is not counted as an unconditional solution.

## Reproduction and scope
Pinned isolated Lean 4.33.1 (parent pin unchanged) and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Use F3_MATHLIB pointing to that Mathlib checkout with cached imports and run bash research/f3-thirteen-aligned/check.sh. The script verifies immutable parent blobs, copies the parent F3Nine with the same narrow Imports adapter used by #29, freshly builds all parent and new modules with fatal warnings, audits 31 new named declarations and 47 parent reports against propext/Classical.choice/Quot.sound, and compares both Python replay modes. Root Lake build is not claimed.

Replay covers 54,274 actual strict cuts, 847 saturated cuts, 19 nonvacuous double-saturation cases, 24,226 regular geometries, and 1,680 thirteen-label windows (870 aligned, 810 regular). The finite scan is corroboration only. Removing saturation permits a small dividing label at N=3,k=0,S={1}; N=4,k=0,S={2,3,4} is a positive double-saturation example. The old and new profile counts are checked independently.

New proof mechanism extends PR #29's strict slots and PR #22's reflection geometry; no mathematical priority claim. The parent code and canonical f3 are unchanged. Draft only, no merge or upstream submission.
