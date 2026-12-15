# Arithmetic cut graphs: regular twelve-label case

**Scope: unconditional finite theorem for actual regular integer windows,
not the complete f3(12) equality.** Stacked on #18 at
0290764aff550959d1e89769a846f63c04c296da. Parent source is unchanged.
The parent excluded five abstract ordered cut profiles; the new module
constructs these graphs directly from actual multiples, then proves
the regular twelve-label obstruction impossible. The definition is
not an assumed geometric model.

For labels S ⊆ [1,N] and a finite integer neighborhood G in
(k,k+3N) containing all multiples of every label there, define
E_c as all pairs (w,t)∈G×G with

    w ≤ c < t,  t-w∈S,  (t-w) | w.

No chosen matching or AP witness is required. The cut-edge gap map
is injective: if distinct left points had the same gap a, both
would be multiples of a within a width strictly smaller than a.
Every label supplies a cut edge via w=c−c%a. At the second cut
the open endpoint can fail only if a=N and N divides k.
With this exception excluded, both cut cardinalities equal |S|.

For c=k+N and c=k+2N, the three ordered windows partition G.
Consecutive multiples give successor and predecessor membership,
and if the reflected point crosses the other cut it automatically
lies in the other cut graph. This proves every field of the unchanged
Geometry structure; it is the missing actual-window bridge of #18.
The extremal-row capacity and the separate rectangle capacities,
for |S|=12 and |G|≤11, force precisely the five regular profiles.
The parent's proven exclusions then imply 12≤|G|.

Headline: regular_nat_window_card. Actual natural labels and
neighborhood, strict endpoints, every original multiple retained,
N∉S or N∤k. No geometry or Hall hypothesis remains.
The parent eleven theorem is not needed for this twelve-card result.

**Remaining:** the aligned case N∈S and N|k. A complete Hall
assembly must handle this case on each deficient subset, then
transport to real starting points. Do not claim f3(12)=12 here.
Example N=2,k=2,S={2}: the second standard cut has successor 8
exactly at the excluded endpoint. The exception is real.

Local audit: Lean 4.35.0-rc2 with Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55. Parent Extremal and new
Regular compiled with warnings fatal. The root repository has a
different toolchain; the dedicated workflow builds an isolated
two-file package and replays exact checks. No full root Lake build,
mathematical priority, or external submission is claimed.
