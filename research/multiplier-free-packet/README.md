# Multiplier-free actual-window packet

Choose distinct positive row spacings `dᵢ` and a finite increasing sequence of integer marks relative to its first mark (zero). Each row has first mark `fᵢ`, last mark `lᵢ`, and must be an exact progression with step `dᵢ`. Set `L = 3 max dᵢ`, `Y = last union mark`, `A₀ = max (fᵢ − dᵢ)`, `B₀ = min (lᵢ + dᵢ − L)`.

The open window exists relative to these marks iff `A₀ ≤ B₀`, `A₀ < 0`, `Y − L < B₀`, and `Y < L`. To turn these relative marks into multiples, solve `t ≡ −fᵢ (mod dᵢ)`: generalized CRT says this is possible iff `gcd(dᵢ,dⱼ) | fᵢ − fⱼ` for every pair. Translate by arbitrary positive multiples of the lcm to get arbitrarily far-right realizations. If two rows share a mark, their gcd condition follows automatically. Thus unbounded first multipliers and the window origin can be eliminated before searching. On a one-ray integer leaf the arithmetic check is scale-invariant, so a primitive generator suffices.

The Lean file checks the real band equivalence (strict endpoints), exact progression membership once translated, and the shared-mark gcd simplification. The global CRT-to-leaf composition and enumeration coverage are written/open respectively. No claim to settle f₃(14). Local replay Lean 4.33.1 with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474; dedicated CI pins both.
