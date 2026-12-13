# Minimal Hall cuts as arithmetic divisibility constraints

Unconditional finite theorem, not f3(12)=12. Parent main 5dfe738e9acb0ffa156b9777fcf5ef77f38bfa62.
The earlier eleven-element proof branches and twelve-element reflection/crossed-row branches
were inspected; this is a separate minimal-Hall/exclusive-incidence approach.
No unmerged result or classical port is imported. Worldwide priority unverified.

For any finite ambient V and divisors S, let G(S)={z in V: some a in S divides z}.
A minimal defect means |G(S)|<|S| but |G(T)|>=|T| for every proper T subset S.
Every actual failure of injective matching has such a subfamily by Hall and descent.
Then |G(S)|=|S|-1, and for every nonempty B subset S:
    |G(S) minus G(S minus B)| + 1 <= |B|.
In particular every z in G(S) is divisible by at least two distinct members of S.

For positive d, put B_d={a in S:d does not divide a}.
All multiples of a member of S not divisible by d are exclusive to B_d.
For a in B_d with a>0, the exact reduced period is r=d/gcd(d,a):
    d divides a*k iff r divides k.
Among h consecutive multiplier indices t,...,t+h-1, if h<=K*r,
at most K are divisible by r (inject each blocked index into its block i/r).
If all h corresponding a-multiples are in V, the other h-K distinct points
consume the exclusive budget. Hence
    h+1 <= |B_d|+K.
This handles composite d and prime powers, without an independence assumption.

For the actual strict integer window V=(X,X+3N), every a in [1,N] has
two consecutive multiples, and every a<N has three. Hence every
nonempty B_d has size at least 2. In particular any positive modulus
dividing every label except one necessarily divides that label too.
For any prime p>=3, a nonempty B_p has size at least 3: if there are at
least two exceptions, one is strictly below N and its three consecutive
multiples yield two points not divisible by p. For primitive gcd-one
minimal obstructions this means no prime occurs in all labels, and
none occurs in all but one (or, for odd primes, all but two).
The strict inequality h*a<3N is required for the h-consecutive guarantee;
N=2, X=2, a=2 has only 4,6, not 8.

The real-window transport is certified in the direction needed:
a failure of full matching at any real x>=0 implies a minimal defect
in the smaller strict integer window at floor(x). We do not claim the
converse. The matching uses one natural multiple per subtype member of A,
equivalent by indexing to the canonical full-cardinality requirement.
The final f3 supremum wrapper is not imported or claimed.

Sparse control V={4,6}, S={1,2,3} is genuinely minimally deficient
and d=3 has two exceptions and one exclusive point, so the budget is sharp.
It is not an actual 3N window and falsifies applying the odd-prime corollary
without the window hypothesis. V={6,12}, S={2,3,6} is another sparse control
with only one exception to divisibility by 3.

Next flip: retain these exclusive cut budgets together with the geometric
pair capacity at the twelve-label frontier. Need rule out the remaining
aligned-endpoint or larger-cardinality actual obstructions, not merely an
abstract incidence pattern. No f3(12) or global claim follows here.
Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
isolated research audit; main's older port toolchain is unchanged.
Run ERDOS650_MATHLIB=/path/to/pinned/mathlib bash research/primitive-hall-cuts/check.sh.

