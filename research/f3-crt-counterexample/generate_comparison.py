"""Check the two previous laws against the new threshold inside Lean."""
from pathlib import Path
from verify_path import MOSAIC
from compare_nineteen import SEVENTEEN
from binary_log import interval
from generate_nineteen import c, q

out = ['''import NineteenTransfer

/-! Strict cross-multiplied comparisons against the actual Mosaic and PR 97 laws.
The source equals difference entropy since each path has distinct differences.
The larger of X and the sum suffices for each upper comparison. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
namespace Erdos650Three.PathComparison
open Cert Real Constant3b Finset

private theorem below {α : Type} [Fintype α] (w : α → ℕ) (f : α → ℤ)
    (N k D M a b : ℕ) (hn : 0 < N) (hb : 0 < b) (ha : 0 < a)
    (hq : path19 = (a:ℝ) / b)
    (hd : value w w N k ≤ (D:ℝ) * log 2)
    (hm : (M:ℝ) * log 2 ≤ value w (fiber w f) N k)
    (hlt : b*D < a*M) :
    sourceEntropy (law w N) < path19 * information (law w N) f := by
  let t := (N:ℝ) * (2:ℝ)^k
  have eq : t * information (law w N) f = value w (fiber w f) N k := by
    have hf (i : α) : marginal (law w N) f (f i) = law (fiber w f) N i := by
      simp only [marginal, law, fiber, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
        div_eq_mul_inv, sum_mul, ite_mul, zero_mul]
    simp only [information, surprise, hf, value, t]
  have h := mul_lt_mul_of_pos_right (show (b:ℝ)*D < (a:ℝ)*M by exact_mod_cast hlt)
    (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_assoc,mul_assoc] at h
  have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ b))
    (h.trans_le (mul_le_mul_of_nonneg_left hm (by positivity)))
  rw [← eq] at hh
  change (b:ℝ) * (t * sourceEntropy (law w N)) < _ at hh
  rw [hq,div_mul_eq_mul_div,lt_div_iff₀ (by positivity),mul_comm _ (b:ℝ)]
  apply lt_of_mul_lt_mul_left _ (by unfold t; positivity : 0 ≤ t)
  rw [mul_left_comm t, mul_left_comm t (a:ℝ)]
  exact hh

''']


def vector(name, values, dtype='ℕ'):
    out.append(f'def {name} (i : Fin {len(values)}) : {dtype} := match i.val with\n')
    for i, val in enumerate(values):
        out.append(f"  | {i if i+1<len(values) else '_'} => {val}\n")
    out.append('\n')


for label, weights, k in [('Mosaic', MOSAIC, 180), ('Prior17', SEVENTEEN, 752)]:
    n = len(weights) - 1
    idx = range(-n, n+1)
    w = [weights[abs(i)] for i in idx]
    x = [1+i//2 for i in idx]
    y = x[::-1]
    N = sum(w)
    l, u = interval(N, k)
    D = sum(t*(u-interval(t,k)[0]) for t in w)
    out.append(f'namespace {label}\n')
    for name, values, typ in [('w',w,'ℕ'),('x',x,'ℤ'),('y',y,'ℤ')]:
        vector(name,values,typ)
    for f, expr in [(x, 'x'), ([a+b for a,b in zip(x,y)], '(fun i => x i + y i)')]:
        v = [sum(t for t,z in zip(w,f) if z==i) for i in f]
        M = sum(t*(l-interval(j,k)[1]) for t,j in zip(w,v))
        if q*D < c*M:
            break
    assert q*D < c*M
    for key, data in [('src',w),('proj',v)]:
        lo, hi = zip(*(interval(t,k) for t in data))
        vector(key+'Lo',lo)
        vector(key+'Hi',hi)
    for key, val in [('N',N),('k',k),('l',l),('u',u),('D',D),('M',M)]:
        out.append(f'def {key} : ℕ := {val}\n')
    out.append(f'''
theorem certified :
    (∑ i, w i) = N ∧ (∀ i, 0 < w i) ∧
    Function.Injective (fun i => x i - y i) ∧
    sourceEntropy (law w N) < path19 *
      max (max (information (law w N) x) (information (law w N) y))
          (information (law w N) (fun i => x i + y i)) := by
  have inj : ∀ i j, x i - y i = x j - y j → i = j := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun {{i j}} => inj i j, ?_⟩
  have hn : 0 < N := by decide +kernel
  have hlog : checkLog N l u k = true := by decide +kernel
  have hd := (value_bounds w w srcLo srcHi k l u hn hlog (by decide +kernel)).2
  have hm := (value_bounds w (fiber w {expr}) projLo projHi k l u hn hlog (by decide +kernel)).1
  rw [show total w u srcLo = D by decide +kernel] at hd
  rw [show total w l projHi = M by decide +kernel] at hm
  have h := below w {expr} N k D M
    {c}
    {q}
    hn (by decide +kernel) (by decide +kernel) rfl hd hm (by decide +kernel)
  exact h.trans_le (mul_le_mul_of_nonneg_left
    {'((le_max_left _ _).trans (le_max_left _ _))' if expr=='x' else '(le_max_right _ _)'} path19_pos.le)

end {label}
#print axioms {label}.certified
''')
out.append('end Erdos650Three.PathComparison\n')
Path(__file__).with_name('PathComparison.lean').write_text(''.join(out))
