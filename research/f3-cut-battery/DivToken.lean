import TreeSound
import DivisibilityModel
import Mathlib.Tactic.LinearCombination

/-!
# A divisibility leaf for the kernel-tree checker

`divOK` is a leaf test in the style of `gapOK` (PR #115's `TreeDefs.lean`).
Its data is two blocks `b = P[p]`, `d = P[q]`, a multiplier `mult ≥ 2`, a
denominator `den ≠ 0` and an equality-only row combination whose generic
value equals `-(divForm b d mult den)`.  That combination proves
`step b = mult * step d`, so the step of `d` divides the step of `b`, and by
`div_cut` and `div_cut_two` the ranks of `b` must nest in those of `d`
(`NestP`).  The leaf closes when the nesting fails.

`div_sound` is proved against `PacketSixteen.DModel`, the model that also
records the divisibility of each label at its last point at or below `N`.
`DModel.model` gives back `Model`, so every existing leaf stays sound, and
`Ranked.dmodel` supplies a `DModel` from an actual window.

This file does not change `dfs`; wiring the leaf in as a token is a change to
`TreeDefs.lean` and `profile_sound` (whose `model` hypothesis becomes a
`DModel`).
-/

set_option autoImplicit false

namespace KernelTree

def divForm (b d : Block) (mult den : Int) : Form :=
  [(b.u, -den), (b.i, den), (d.u, den * mult), (d.i, -(den * mult))]

def MidP (d : Block) (r : Nat) : Prop :=
  r = d.u ∨ r = d.v ∨ (d.u < d.t ∧ d.t < d.v ∧ r = d.t)

instance (d : Block) (r : Nat) : Decidable (MidP d r) := by
  unfold MidP; infer_instance

/-- What `div_cut` and `div_cut_two` force when the step of `d` properly divides
the step of `b`. -/
def NestP (b d : Block) : Prop :=
  b.i ≤ d.i ∧ d.j ≤ b.j ∧ MidP d b.u ∧ MidP d b.v ∧
  (b.u < b.t ∧ b.t < b.v → MidP d b.t) ∧
  (b.u < b.v → b.u = d.u ∧ b.v = d.v ∧ d.u < d.t ∧ d.t < d.v)

instance (b d : Block) : Decidable (NestP b d) := by
  unfold NestP; infer_instance

def divOK (n L H : Nat) (s : Bool) (P : List Block) (p q : Nat) (mult den : Int)
    (ts : List (Nat × Int)) : Bool :=
  match P[p]?, P[q]?, comb n L H s P ts with
  | some b, some d, some (g, c, m, e) =>
      decide (2 ≤ mult) && den != 0 && e && c == 0 &&
        g + (divForm b d mult den).eval gen == 0 &&
        decide (m + (divForm b d mult den).mass < massBound) && !decide (NestP b d)
  | _, _, _ => false

variable {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {S : Finset PacketSixteen.Block} {P : List Block}

theorem div_sound {k : ℤ} (h : PacketSixteen.DModel k x n L H s S)
    (hP : ∀ b ∈ P, ∃ b' ∈ S, conv b' = b)
    {p q : ℕ} {mult den : ℤ} {ts : List (ℕ × ℤ)}
    (hf : divOK n L H s P p q mult den ts = true) : False := by
  unfold divOK at hf
  split at hf
  · rename_i b d g c m e hb hd hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hf
    obtain ⟨⟨⟨⟨⟨⟨m2, den0⟩, e1⟩, c0⟩, gz⟩, mb⟩, nest⟩ := hf
    obtain ⟨F, hg, hm, -, he⟩ := comb_sound (rows_hold h.model hP) ts g c m e hc
    have z := vanish (F := F ++ divForm b d mult den) (by rw [Form.mass_append, ← hm]; exact mb)
      (by rw [Form.eval_append, ← hg]; exact gz) x
    rw [Form.eval_append, he e1, c0] at z
    obtain ⟨b', hb', rfl⟩ := hP b (List.mem_of_getElem? hb)
    obtain ⟨d', hd', rfl⟩ := hP d (List.mem_of_getElem? hd)
    simp only [divForm, Form.eval, conv] at z
    obtain ⟨a, rb, db⟩ := h.blocks b' hb'
    obtain ⟨f, rd, dd⟩ := h.blocks d' hd'
    have sa : x b'.u - x b'.i = a := rb.ap.1
    have sf : x d'.u - x d'.i = f := rd.ap.1
    have zz : den * (a - mult * f) = 0 := by
      rw [← sa, ← sf]
      linear_combination -z
    rcases mul_eq_zero.mp zz with t | t
    · exact den0 t
    · have haf : a = f * mult := by linear_combination t
      have hp : f ∣ a := ⟨mult, haf⟩
      have f0 : 0 < f := rd.step.1
      have hne : a ≠ f := by
        intro hh
        have := mul_le_mul_of_nonneg_left m2 f0.le
        linarith
      obtain ⟨i1, j1, mid⟩ := PacketSixteen.div_cut h.frame rb db rd dd hp
      unfold NestP MidP at nest
      exact nest ⟨i1, j1, mid b'.u (Or.inl rfl), mid b'.v (Or.inr (Or.inl rfl)),
        fun ⟨h1, h2⟩ => mid b'.t (Or.inr (Or.inr ⟨h1, h2, rfl⟩)),
        fun huv => PacketSixteen.div_cut_two h.frame rb db rd dd hp hne huv⟩
  · simp at hf

end KernelTree
