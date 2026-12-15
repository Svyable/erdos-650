# Five-off-anchor exclusion, open 3N windows

**Written unconditional supporting theorem; Lean finite/linear core candidate.**
Not a proof of f3(14), f3(15) or f3(16), and no publication/priority claim.

## Pinned specification and gap ledger

Base 3acb8b6f055d35bfe391f93efc6a95daa966e903; canonical AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd.
The open-3N variant is exactly Erdos650Three.Good and f3 in
research/f3-triangles/F3Nine.lean (blob 8ae20a0b88ba7bc355e1476348bf401e2e2db5e9).
Good m r asks for r distinct labels and distinct natural multiples in
the strict real window (x,x+3N), x>=1, for every m-element subset of [1,N].
Goal: f3(m)=m for m<=16, with f3(17)<=16 already merged (#45).
The draft #37 f3(13)=13 has dedicated exact-head CI success 49137713304.
The original open-2N source statement is separate (FC 650 blob
f4faec8fb343e478c59de0423dabf3e1e7598361).

Backwards: a first failure yields an inclusion-minimal Hall-deficient family
A of q labels, q=14,15,16, with exact union G of q-1 marks. This follows from
Hall and minimality (any q-1 subset has at least q-1 neighbors).
Take the smallest stride a and count its M marks. The target of this
iteration is to exclude t=q-1-M<=5, sharpening #60's written t<=4
exclusion. The remaining frontier is t>=6, not a solved Hall theorem.
Finite scalar/profile and linear shape checks are separate from the
still-unformalized actual-window charge and counting adapters.

## Theorem

For any inclusion-minimal Hall-deficient family of q distinct positive
integer strides <=N in a strict integer window (x,x+3N), q in {14,15,16},
let a=min A. At least six marks in G are not divisible by a. Thus

    3N <= (M+1)a <= (q-6)a.

For the first-failure question with real x, the strict integer window
(floor(x),floor(x)+3N) lies inside the real window. Failure persists.
If all smaller sizes match, minimality in the integer window gives q-1
marks there, so the same restriction applies to that witness.
This is a zero-residue theorem, not an arbitrary-phase transport.

## 1. Disjoint pair charging (improvement over #60)

Put h = number of off-anchor marks u for which a divides 2u.
They all have the same nonzero residue a/2; if a is odd, h=0.
Each stride b is commensurate when a divides 2b.

Every noncommensurate b has at least three consecutive multiples in the
window, except possibly b=N with N dividing x, the sole two-mark exception.
The menu is a consecutive progression of actual multiples. Two anchor
marks cannot occur one or two menu indices apart, because a does not
divide 2b. Therefore any four consecutive menu entries contain two
adjacent off-anchor marks: otherwise at least two of four entries would
be anchor marks separated by at most two. For a menu of length three,
either an adjacent off-anchor pair exists or the pattern is
off-anchor, anchor, off-anchor.

Charge b to an adjacent off-anchor pair whenever possible (full charge,
gap b<=N). Otherwise its menu has exactly three marks, the middle is
anchor, and charge the outer pair (half charge, gap 2b).
The latter satisfies 3N<=4b: the predecessor of the first mark and the
successor of the last mark enclose the window, with distance 4b.
So its gap is at least 3N/2>N.

Within a type the pair determines b. Across the two types the gaps lie
in disjoint ranges. Thus every charged label uses a different unordered
pair of off-anchor marks. In both types the two residues are different:
a divides neither b nor 2b. A long pair (>N) can only be a half charge,
so its endpoint residues are opposite (the midpoint is anchor).
In particular, a pair involving exactly one self-opposite mark cannot
be long. With distinct residues long pairs form a matching.

Let e=1 if there is an uncharged noncommensurate two-mark exception, and
0 otherwise. Commensurate N is counted among the commensurate labels,
not again as an exception. There are at most binom(t,2)-binom(h,2)
available pairs (and every additional equal-residue pair costs another
slot). If c is the number of commensurate strides, then

    q <= c + binom(t,2) - binom(h,2) + e.

No pair is charged twice, unlike the arbitrary-triple bound in #60.

## 2. Couple odd commensurate indices to the same scale

Write y=2N/a, j=floor(y), nu=0 if y is integral and 1 otherwise.
Then e<=nu: a noncommensurate exception b=N requires a not dividing 2N.
The anchor menu gives (M-1)a<3N<=(M+1)a. Thus the scale conditions are

    nu=0: 2(M-1)<3j<=2(M+1);
    nu=1: 3j<2(M+1), 2(M-1)<3(j+1).

For a commensurate b, 2b=k*a with distinct integer k, 2<=k<=j.
Even k cost no extra restriction. Odd k implies a is even; odd-indexed
multiples of b have residue a/2, even-indexed ones residue zero.
There are at most h odd-indexed multiples in the menu and hence at most
2h+1 marks total. There is at least one odd-indexed multiple, even
in the two-mark exception. Therefore

    h>0, 3N<=(2h+2)b=(h+1)k*a.

Combining this with the strict lower anchor length and y>=j (strict
if nu=1) gives (h+1)k>M-1 and 3j+nu<=2(h+1)k.
Let C count the k in [2,j] allowed by the even/odd tests.
Then c<=C. This is stronger than counting odd k independently of N.

## 3. Finite exact arithmetic

Enumerate t=0..5, h=0..t, j=2..floor(2(M+1)/3), nu=0,1, M=q-1-t.
Keep scale-compatible tuples with q<=C+binom(t,2)-binom(h,2)+nu.
The complete residual is below; all are equality cases.

    q t h j nu C paircap
    14 5 1 5 1 3 10
    14 5 1 6 0 4 10
    14 5 2 5 1 4 9
    14 5 2 6 0 5 9
    15 5 1 6 1 4 10

No q=16 residue. No t<5 residue. The finite profile computation
uses only small cardinalities, no coordinate/origin bound.
FiveOffAnchor.lean has the exact list equalities; check.js independently
enumerates the arithmetic and tests actual menus and geometric shapes.

## 4. Eliminate every equality case, without magnitude bounds

Equality forces every pair except the pair of self-opposite marks when
h=2 to be charged. No further equal residues can occur. All five marks
have successive separation at least a: a charged full pair has gap
b>=a, a half pair has gap 2b>=2a, and the exempt pair has distinct
integer marks with equal residue so its gap is at least a.

Order the off-anchor marks p1<p2<p3<p4<p5.

If h=1, all five residues are distinct, all pairs charged, N<4a
(from M=8 or 9 and 3N<=(M+1)a). The extreme gap p5-p1>=4a>N
must be long, so p5-p1>=3N/2. Each vertex has at most one long
partner, because long endpoints have opposite residues and all
residues are distinct. Thus p4-p1<=N and p5-p2<=N. Adding,

    2N >= (p5-p1)+(p4-p2) >= 3N/2+2a > 2N,

contradiction.

If h=2, q=14 and M=8, so N<=3a. For ranks (1,4),(2,5),(1,5),
a pair with one self mark and one nonself mark is charged and has
different residues. Its distance is at least 3a, cannot equal 3a
(same residue would result), and hence exceeds N. But such a pair
cannot be long: the opposite of a self residue is itself.
Therefore the self-status agrees across each of those three pairs.
This forces ranks 1,2,4,5 either all self or all nonself. Exactly
two self marks among the five is then impossible.

All five profiles are excluded. t>=6 follows. The previous bounds
3N/(q-5) improve to 3N/(q-6). This argument uses only elementary
integer arithmetic, not external SMT or a finite coordinate search.

## 5. Reproduction and status

Run node research/f3-five-off-anchor/check.js. Local exact-integer result:
{"profiles":[[14,5,1,5,1],[14,5,1,6,0],[14,5,2,5,1],[14,5,2,6,0],[15,5,1,6,1]],"profileChecks":210,"menuChecks":1232544,"commensurateChecks":483875,"halfOnlyChecks":19610,"alignedExceptions":2371,"geometryChecks":410382}.
The bounded geometric search is a regression test, not the proof.
The existing merged CRT upper control and #37's exact head were read
and checked separately; no new upper construction claimed.
The new dedicated workflow checks the exact PR head, runs the checker,
compiles the eight finite/linear declarations with warnings fatal,
and requires the standard foundational axiom whitelist.
Local Lean is unavailable. No full analytic/combinatorial adapter
or new Lean certification is claimed before the dedicated receipt.
Next: attack t=6 using the same pair injection with repeated full
charges counted and first-failure sliding conditions.
