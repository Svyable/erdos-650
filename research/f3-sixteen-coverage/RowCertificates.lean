import RankLifting

/-! Integer row certificates for frame-free leaves.

A search proposes integer multipliers for the second-difference equations
of selected rows. Lean rebuilds those equations from the rows themselves,
rebuilds the target from the stated contradiction, and checks one integer
identity coefficient by coefficient. The certificate never supplies an
equation, only which selected rows to use, their multipliers and the verdict.

* `steps b d m`: the combination is `m • (step b - step d)` with `m ≠ 0`, for
  two distinct selected rows. The steps coincide, contradicting uniqueness.
* `gaps cs`: the combination is `∑ c • (x (k+1) - x k)` with every `c ≥ 0`,
  one `c > 0`, and every gap inside the ordered marks. Increasing marks make
  it positive, so no increasing assignment satisfies the rows.

Neither verdict uses the window frame, the cut ranks or the step bound.
Reflection is deliberately not handled here: mirroring rows in place can pick
the wrong wall crossing, so reflected leaves must be rebuilt from the
reflected Hall witness. -/
set_option autoImplicit false

namespace PacketSixteen

/-- A linear form `∑ c * x k`, stored as (index, coefficient) pairs. -/
abbrev Form := List (ℕ × ℤ)

def Form.eval (l : Form) (x : ℕ → ℤ) : ℤ := (l.map fun p => p.2 * x p.1).sum

def Form.coef (l : Form) (k : ℕ) : ℤ := (l.map fun p => if p.1 = k then p.2 else 0).sum

def Form.scale (c : ℤ) (l : Form) : Form := l.map fun p => (p.1, c * p.2)

/-- `∑_{k < M} coef k * x k`. -/
def Form.dense (l : Form) (M : ℕ) (x : ℕ → ℤ) : ℤ :=
  ((List.range M).map fun k => l.coef k * x k).sum

theorem Form.eval_nil (x : ℕ → ℤ) : Form.eval [] x = 0 := rfl

theorem Form.eval_cons (p : ℕ × ℤ) (l : Form) (x : ℕ → ℤ) :
    Form.eval (p :: l) x = p.2 * x p.1 + l.eval x := by
  simp [Form.eval]

theorem Form.eval_append (l m : Form) (x : ℕ → ℤ) :
    (l ++ m).eval x = l.eval x + m.eval x := by
  simp [Form.eval]

theorem Form.eval_scale (c : ℤ) (l : Form) (x : ℕ → ℤ) :
    (Form.scale c l).eval x = c * l.eval x := by
  induction l with
  | nil => simp [Form.scale, Form.eval]
  | cons p l ih =>
    have h : (Form.scale c (p :: l)) = (p.1, c * p.2) :: Form.scale c l := rfl
    rw [h, Form.eval_cons, Form.eval_cons, ih, Int.mul_add, Int.mul_assoc]

theorem Form.coef_nil (k : ℕ) : Form.coef [] k = 0 := rfl

theorem Form.coef_cons (p : ℕ × ℤ) (l : Form) (k : ℕ) :
    Form.coef (p :: l) k = (if p.1 = k then p.2 else 0) + l.coef k := by
  simp [Form.coef]

private theorem sum_map_add (L : List ℕ) (f g : ℕ → ℤ) :
    (L.map fun k => f k + g k).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_zero (L : List ℕ) :
    (L.map fun _ => (0 : ℤ)).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_point (x : ℕ → ℤ) (i : ℕ) (c : ℤ) :
    ∀ M, ((List.range M).map fun k => (if i = k then c else 0) * x k).sum =
      if i < M then c * x i else 0 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h : i = M
    · subst h
      simp
    · have : ¬ i < M ↔ ¬ i < M + 1 := by omega
      by_cases hl : i < M
      · simp [hl, h, show i < M + 1 by omega]
      · simp [hl, h, this.mp hl]

theorem Form.eval_eq_dense (x : ℕ → ℤ) (M : ℕ) :
    ∀ l : Form, (∀ p ∈ l, p.1 < M) → l.eval x = l.dense M x := by
  intro l
  induction l with
  | nil =>
    intro _
    simp only [Form.dense, Form.coef_nil, Int.zero_mul, sum_map_zero, Form.eval_nil]
  | cons p l ih =>
    intro hl
    have hp : p.1 < M := hl p (by simp)
    have rest := ih fun q hq => hl q (by simp [hq])
    simp only [Form.dense] at rest ⊢
    simp only [Form.coef_cons, Int.add_mul]
    rw [sum_map_add, sum_point x p.1 p.2 M, if_pos hp, Form.eval_cons, rest]

/-- Equal coefficients below `M`, with all indices below `M`, give equal values. -/
theorem Form.eval_eq_of_coef {l t : Form} {M : ℕ} (x : ℕ → ℤ)
    (hl : ∀ p ∈ l, p.1 < M) (ht : ∀ p ∈ t, p.1 < M)
    (hc : ∀ k < M, l.coef k = t.coef k) : l.eval x = t.eval x := by
  rw [Form.eval_eq_dense x M l hl, Form.eval_eq_dense x M t ht, Form.dense, Form.dense]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [hc k (List.mem_range.mp hk)]

/-- The three second-difference equations of a row, rebuilt from the row. -/
def Block.eq₁ (b : Block) : Form := [(b.u, 2), (b.i, -1), (b.t, -1)]
def Block.eq₂ (b : Block) : Form := [(b.t, 1), (b.u, -1), (b.v, -1), (b.s, 1)]
def Block.eq₃ (b : Block) : Form := [(b.v, 2), (b.s, -1), (b.j, -1)]

theorem RowEquations.eq₁ {x : ℕ → ℤ} {b : Block} (h : RowEquations x b) :
    b.eq₁.eval x = 0 := by
  obtain ⟨a, h1, h2, -, -⟩ := h
  simp only [Block.eq₁, Form.eval_cons, Form.eval_nil]
  omega

theorem RowEquations.eq₂ {x : ℕ → ℤ} {b : Block} (h : RowEquations x b) :
    b.eq₂.eval x = 0 := by
  obtain ⟨a, -, h2, h3, -⟩ := h
  simp only [Block.eq₂, Form.eval_cons, Form.eval_nil]
  omega

theorem RowEquations.eq₃ {x : ℕ → ℤ} {b : Block} (h : RowEquations x b) :
    b.eq₃.eval x = 0 := by
  obtain ⟨a, -, -, h3, h4⟩ := h
  simp only [Block.eq₃, Form.eval_cons, Form.eval_nil]
  omega

/-- A selected row with multipliers for its three equations. -/
abbrev Term := Block × ℤ × ℤ × ℤ

def combine : List Term → Form
  | [] => []
  | (b, p, q, r) :: rs => Form.scale p b.eq₁ ++ Form.scale q b.eq₂ ++ Form.scale r b.eq₃ ++ combine rs

theorem combine_eval {x : ℕ → ℤ} :
    ∀ rs : List Term, (∀ r ∈ rs, RowEquations x r.1) → (combine rs).eval x = 0
  | [], _ => rfl
  | (b, p, q, r) :: rs, h => by
    have hb : RowEquations x b := h (b, p, q, r) (by simp)
    have hr := combine_eval rs fun t ht => h t (by simp [ht])
    simp only [combine, Form.eval_append, Form.eval_scale, hb.eq₁, hb.eq₂, hb.eq₃, hr]
    omega

/-- The contradiction a certificate claims. -/
inductive Verdict where
  | steps (b d : Block) (m : ℤ)
  | gaps (cs : List (ℕ × ℤ))
  deriving DecidableEq, Repr

/-- `∑ c * (x (k+1) - x k)`. -/
def gapForm : List (ℕ × ℤ) → Form
  | [] => []
  | (k, c) :: cs => (k + 1, c) :: (k, -c) :: gapForm cs

/-- The target is rebuilt from the verdict, never supplied as a form. -/
def Verdict.target : Verdict → Form
  | .steps b d m => [(b.u, m), (b.i, -m), (d.u, -m), (d.i, m)]
  | .gaps cs => gapForm cs

structure RowCert where
  rows : List Term
  verdict : Verdict
  bound : ℕ
  deriving DecidableEq, Repr

def Verdict.ok (n : ℕ) (S : Family) : Verdict → Bool
  | .steps b d m => decide (b ∈ S) && decide (d ∈ S) && decide (b ≠ d) && decide (m ≠ 0)
  | .gaps cs => cs.all (fun p => decide (0 ≤ p.2) && decide (p.1 + 1 < n)) &&
      cs.any (fun p => decide (0 < p.2))

/-- The whole leaf check: selected rows, one coefficient identity, one verdict. -/
def RowCert.check (n : ℕ) (S : Family) (c : RowCert) : Bool :=
  c.rows.all (fun r => decide (r.1 ∈ S)) &&
  (combine c.rows).all (fun p => decide (p.1 < c.bound)) &&
  c.verdict.target.all (fun p => decide (p.1 < c.bound)) &&
  (List.range c.bound).all (fun k => decide ((combine c.rows).coef k = c.verdict.target.coef k)) &&
  c.verdict.ok n S

theorem gapForm_eval (x : ℕ → ℤ) :
    ∀ cs : List (ℕ × ℤ), (gapForm cs).eval x =
      ((cs.map fun p => p.2 * (x (p.1 + 1) - x p.1))).sum
  | [] => rfl
  | (k, c) :: cs => by
    simp only [gapForm, Form.eval_cons, gapForm_eval x cs, List.map_cons, List.sum_cons,
      Int.neg_mul, Int.mul_sub]
    omega

theorem gapSum_nonneg {n : ℕ} {x : ℕ → ℤ} (mono : ∀ i j, i < j → j < n → x i < x j) :
    ∀ cs : List (ℕ × ℤ), (∀ p ∈ cs, 0 ≤ p.2 ∧ p.1 + 1 < n) →
      0 ≤ (cs.map fun p => p.2 * (x (p.1 + 1) - x p.1)).sum
  | [], _ => by simp
  | p :: cs, h => by
    have hp := h p (by simp)
    have g := mono p.1 (p.1 + 1) (by omega) hp.2
    have t : 0 ≤ p.2 * (x (p.1 + 1) - x p.1) := Int.mul_nonneg hp.1 (by omega)
    have r := gapSum_nonneg mono cs fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.sum_cons]
    omega

theorem gapSum_pos {n : ℕ} {x : ℕ → ℤ} (mono : ∀ i j, i < j → j < n → x i < x j) :
    ∀ cs : List (ℕ × ℤ), (∀ p ∈ cs, 0 ≤ p.2 ∧ p.1 + 1 < n) → (∃ p ∈ cs, 0 < p.2) →
      0 < (cs.map fun p => p.2 * (x (p.1 + 1) - x p.1)).sum
  | [], _, ⟨_, hp, _⟩ => by simp at hp
  | p :: cs, h, ⟨q, hq, pos⟩ => by
    have hp := h p (by simp)
    have g := mono p.1 (p.1 + 1) (by omega) hp.2
    have r := gapSum_nonneg mono cs fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hq with rfl | hq
    · have : 0 < q.2 * (x (q.1 + 1) - x q.1) := Int.mul_pos pos (by omega)
      omega
    · have t : 0 ≤ p.2 * (x (p.1 + 1) - x p.1) := Int.mul_nonneg hp.1 (by omega)
      have := gapSum_pos mono cs (fun q hq => h q (by simp [hq])) ⟨q, hq, pos⟩
      omega

private theorem check_parts {n : ℕ} {S : Family} {c : RowCert} (h : c.check n S = true) :
    (∀ r ∈ c.rows, r.1 ∈ S) ∧
    (∀ x : ℕ → ℤ, (combine c.rows).eval x = c.verdict.target.eval x) ∧
    c.verdict.ok n S = true := by
  simp only [RowCert.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨rows, hl⟩, ht⟩, hc⟩, ok⟩ := h
  exact ⟨rows, fun x => Form.eval_eq_of_coef x hl ht hc, ok⟩

/-- What a checked certificate gives, before choosing the clash constructor. -/
theorem RowCert.meaning {n : ℕ} {S : Family} (c : RowCert) (h : c.check n S = true) :
    (∃ b d : Block, b ∈ S ∧ d ∈ S ∧ b ≠ d ∧ ∀ x : ℕ → ℤ, (∀ e ∈ S, RowEquations x e) →
      x b.u - x b.i = x d.u - x d.i) ∨
    (∀ x : ℕ → ℤ, (∀ i j, i < j → j < n → x i < x j) → (∀ e ∈ S, RowEquations x e) → False) := by
  obtain ⟨rows, same, ok⟩ := check_parts h
  have zero : ∀ x : ℕ → ℤ, (∀ b ∈ S, RowEquations x b) → c.verdict.target.eval x = 0 :=
    fun x hx => by rw [← same x]; exact combine_eval _ fun r hr => hx _ (rows r hr)
  cases hv : c.verdict with
  | steps b d m =>
    rw [hv] at ok zero
    simp only [Verdict.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hb, hd⟩, ne⟩, hm⟩ := ok
    refine .inl ⟨b, d, hb, hd, ne, fun x hx => ?_⟩
    have z := zero x hx
    simp only [Verdict.target, Form.eval_cons, Form.eval_nil, Int.neg_mul] at z
    have : m * ((x b.u - x b.i) - (x d.u - x d.i)) = 0 := by
      simp only [Int.mul_sub]
      omega
    rcases Int.mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hm
    · omega
  | gaps cs =>
    rw [hv] at ok zero
    simp only [Verdict.ok, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at ok
    obtain ⟨all, some⟩ := ok
    refine .inr fun x mono hx => ?_
    have z := zero x hx
    simp only [Verdict.target, gapForm_eval] at z
    have := gapSum_pos mono cs (fun p hp => all p hp) some
    omega

/-- A checked certificate is a clash. -/
theorem RowCert.sound {n : ℕ} {S : Family} (c : RowCert) (h : c.check n S = true) :
    Clash n S := by
  rcases c.meaning h with ⟨b, d, hb, hd, ne, forced⟩ | none
  · exact .steps hb hd ne forced
  · exact .linear none

/-- A fifteen-mark packet that passes every pairwise affine test and the
full-frame linear relaxation, refuted by equal steps alone: three rows force
`x 8 - x 3 = x 4 - x 0`. -/
def equalStepPacket : Family :=
  {⟨3,8,11,3,8,11⟩, ⟨3,7,10,3,7,10⟩, ⟨3,5,9,3,5,9⟩, ⟨3,4,8,4,8,9⟩, ⟨2,8,12,2,8,12⟩,
    ⟨2,7,11,2,7,11⟩, ⟨2,6,10,2,6,10⟩, ⟨1,7,12,1,7,12⟩, ⟨1,8,13,1,8,13⟩, ⟨1,6,11,1,6,11⟩,
    ⟨1,5,10,1,5,10⟩, ⟨0,7,13,0,7,13⟩, ⟨0,6,12,0,6,12⟩, ⟨0,5,11,0,5,11⟩, ⟨0,4,9,0,4,9⟩}

def equalStepCert : RowCert :=
  { rows := [(⟨3,4,8,4,8,9⟩, 1, 0, 1), (⟨0,4,9,0,4,9⟩, -1, 0, 0)],
    verdict := .steps ⟨3,8,11,3,8,11⟩ ⟨0,4,9,0,4,9⟩ 1, bound := 15 }

theorem equalStepPacket_clash : Clash 15 equalStepPacket :=
  equalStepCert.sound (n := 15) (by decide +kernel)

/-- Sven's positive-gap witness (`PositiveGapWitness.lean`) as a checked
certificate: the five rows force `4 * g₉ + g₁₁ = 0`. -/
def positiveGapRows : Family :=
  {⟨2,8,12,2,8,12⟩, ⟨2,7,11,2,7,11⟩, ⟨2,5,8,5,8,9⟩, ⟨1,7,12,1,7,12⟩, ⟨1,4,7,4,7,10⟩}

def positiveGapCert : RowCert :=
  { rows := [(⟨2,8,12,2,8,12⟩, -3, 0, 0), (⟨2,7,11,2,7,11⟩, 1, 0, 0),
      (⟨2,5,8,5,8,9⟩, 2, 0, 4), (⟨1,7,12,1,7,12⟩, 2, 0, 0), (⟨1,4,7,4,7,10⟩, -2, 0, -4)],
    verdict := .gaps [(9, 4), (11, 1)], bound := 13 }

theorem positiveGapRows_clash : Clash 14 positiveGapRows :=
  positiveGapCert.sound (n := 14) (by decide +kernel)

end PacketSixteen
#print axioms PacketSixteen.RowCert.sound
#print axioms PacketSixteen.equalStepPacket_clash
#print axioms PacketSixteen.positiveGapRows_clash
