# Reflected event starts for Erdős #650

Fix a finite set A of positive integers, a natural width w and a natural rank r.
At start x we seek r distinct labels in A and r distinct natural numbers in
the open interval (x, x+w), each divisible by its assigned label.

## The test

Put L = lcm(A), with L = 1 for the empty set. For each integer x from 1 to L,
keep x precisely when both conditions hold.

1. Either x = 1 or some label divides x.
2. The representative of −x−w modulo L in [1,L] is at least x.

Matching at all retained starts is equivalent to matching at every real x ≥ 1.
For instance, A = {3,4,5} and w = 10 give 60 starts in one period, 37 after
the first test and 21 after both. The minimum matching size is 3.

## Proof by the first failure

A matching at floor(x) works at x because its targets are integers and the
right endpoint only increases. Translation by a multiple of L preserves
divisibility, so a failure has a first integer representative x in [1,L].

If x > 1 and no label divides x, a matching at x−1 still works. The only
integer target lost when moving the window is x itself, which no label can use.

If an earlier positive y satisfies L ∣ x+y+w, take a matching at y. Keep all
labels and replace each target b by x+y+w−b. This reverses the two strict
inequalities and sends distinct targets to distinct targets. Every assigned
label divides both terms of the difference. This contradicts failure at x.
The earlier y need not be an event, which is why the Lean argument uses
strong induction. Fixed points of reflection remain eligible for testing.

## Scope and provenance

For the function f in [problem 650](https://www.erdosproblems.com/650), set
w = 2N and quantify over every m-element subset of [1,N]. The final theorem
preserves the set of feasible ranks before taking its supremum. The reduction
is finite for each A. It leaves N unbounded and gives no growth estimate.

The definitions and five preliminary results come from
[Formal Conjectures #10636](https://github.com/google-deepmind/formal-conjectures/pull/10636)
via [the pinned extraction](https://github.com/Svyable/erdos-650/tree/1b301255e12a56d7692ecb0da29797dd4e67d3fd/palomar-finite-starts).
The last two statements add reflection and its application to f. No priority
claim is made. This branch is a standalone project for registry review.
Do not merge its root tree into the research branch.

## Verification

Run `lake exe cache get`, `lake env lean -DwarningAsError=true Solution.lean`
and `lake env lean Challenge.lean`. Then run `lake build Challenge Solution`
and `lake env leanchecker Solution`. The workflow audits all seven axiom reports.
Challenge contains statement placeholders by design. Solution imports only
Mathlib. Comparator verification against comparator.json is a separate check.
