import TreeDefs
import PacketClosure
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
namespace KernelTree

/-! ## Forms evaluated at the generic point -/

theorem Form.eval_nil (x : ℕ → ℤ) : Form.eval x [] = 0 := rfl
theorem Form.eval_cons (x : ℕ → ℤ) (e : ℕ × ℤ) (f : Form) :
    Form.eval x (e :: f) = e.2 * x e.1 + Form.eval x f := rfl

theorem Form.eval_append (x : ℕ → ℤ) (F G : Form) :
    Form.eval x (F ++ G) = Form.eval x F + Form.eval x G := by
  induction F with
  | nil => simp [Form.eval]
  | cons e f ih => simp only [List.cons_append, Form.eval_cons, ih]; ring

theorem Form.mass_append (F G : Form) : Form.mass (F ++ G) = Form.mass F + Form.mass G := by
  induction F with
  | nil => simp [Form.mass]
  | cons e f ih => simp only [List.cons_append, Form.mass, ih]; omega

def scale (l : ℤ) (F : Form) : Form := F.map fun e => (e.1, l * e.2)

theorem Form.eval_scale (x : ℕ → ℤ) (l : ℤ) (F : Form) :
    Form.eval x (scale l F) = l * Form.eval x F := by
  induction F with
  | nil => simp [scale, Form.eval]
  | cons e f ih =>
    simp only [scale, List.map_cons, Form.eval_cons] at ih ⊢
    rw [ih]; ring

theorem Form.mass_scale (l : ℤ) (F : Form) :
    Form.mass (scale l F) = l.natAbs * Form.mass F := by
  induction F with
  | nil => simp [scale, Form.mass]
  | cons e f ih =>
    simp only [scale, List.map_cons, Form.mass] at ih ⊢
    rw [ih, Int.natAbs_mul]; ring

theorem Form.eval_smul (x : ℕ → ℤ) (k : ℤ) (F : Form) :
    Form.eval (fun v => k * x v) F = k * Form.eval x F := by
  induction F with
  | nil => simp [Form.eval]
  | cons e f ih => simp only [Form.eval_cons, ih]; ring

def c0 : Form → ℤ
  | [] => 0
  | e :: f => (if e.1 = 0 then e.2 else 0) + c0 f

def tl : Form → Form
  | [] => []
  | e :: f => if e.1 = 0 then tl f else (e.1 - 1, e.2) :: tl f

theorem eval_split (x : ℕ → ℤ) (F : Form) :
    F.eval x = c0 F * x 0 + (tl F).eval (fun v => x (v+1)) := by
  induction F with
  | nil => simp [Form.eval, c0, tl]
  | cons e f ih =>
    obtain ⟨v, c⟩ := e
    by_cases h : v = 0
    · subst h; simp only [Form.eval_cons, c0, tl, if_true, ih]; ring
    · simp only [Form.eval_cons, c0, tl, h, if_false, ih]
      obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp; ring

theorem mass_split (F : Form) : (c0 F).natAbs + (tl F).mass ≤ F.mass := by
  induction F with
  | nil => simp [Form.mass, c0, tl]
  | cons e f ih =>
    obtain ⟨v, c⟩ := e
    by_cases h : v = 0
    · simp only [c0, tl, h, if_true, Form.mass]
      have := Int.natAbs_add_le c (c0 f)
      omega
    · simp only [c0, tl, h, if_false, Form.mass, zero_add]
      omega

theorem gen_zero : gen 0 = 1 := rfl

theorem gen_succ (v : ℕ) : gen (v+1) = 18446744073709551616 * gen v := by
  simp only [gen, pow_succ, Int.ofNat_eq_natCast]
  push_cast; ring

theorem eval_gen_split (F : Form) :
    F.eval gen = c0 F + 18446744073709551616 * (tl F).eval gen := by
  rw [eval_split gen F, gen_zero]
  have : (fun v => gen (v+1)) = fun v => 18446744073709551616 * gen v := funext gen_succ
  rw [this, Form.eval_smul]; ring

theorem bound_tl {K : ℕ} (F : Form) (h : ∀ e ∈ F, e.1 < K+1) : ∀ e ∈ tl F, e.1 < K := by
  induction F with
  | nil => simp [tl]
  | cons e f ih =>
    have he := h e (by simp)
    have hf : ∀ e ∈ f, e.1 < K+1 := fun e m => h e (by simp [m])
    by_cases z : e.1 = 0
    · simp only [tl, z, if_true]; exact ih hf
    · simp only [tl, z, if_false, List.mem_cons]
      rintro d (rfl|m)
      · simp; omega
      · exact ih hf d m

theorem zero_of_gen : ∀ (K : ℕ) (F : Form), (∀ e ∈ F, e.1 < K) → F.mass < massBound →
    F.eval gen = 0 → ∀ x, F.eval x = 0
  | 0, F, hK, _, _, x => by
    cases F with
    | nil => rfl
    | cons e f => exact absurd (hK e (by simp)) (Nat.not_lt_zero _)
  | K+1, F, hK, hm, hg, x => by
    have s := mass_split F
    have e := eval_gen_split F
    unfold massBound at hm
    have c : c0 F = 0 := by omega
    have t : (tl F).eval gen = 0 := by omega
    have := zero_of_gen K (tl F) (bound_tl F hK) (by unfold massBound; omega) t
      (fun v => x (v+1))
    rw [eval_split x F, c, this]; ring

theorem exists_bound (F : Form) : ∃ K, ∀ e ∈ F, e.1 < K := by
  induction F with
  | nil => exact ⟨0, by simp⟩
  | cons e f ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨max K (e.1+1), ?_⟩
    simp only [List.mem_cons]
    rintro d (rfl|m)
    · omega
    · have := hK d m; omega

theorem vanish {F : Form} (hm : F.mass < massBound) (hg : F.eval gen = 0) (x : ℕ → ℤ) :
    F.eval x = 0 := by
  obtain ⟨K, hK⟩ := exists_bound F
  exact zero_of_gen K F hK hm hg x

/-! ## Rows -/

open PacketSixteen in
def conv (b : PacketSixteen.Block) : Block := ⟨b.i, b.u, b.t, b.s, b.v, b.j⟩

theorem conv_inj {b d : PacketSixteen.Block} (h : conv b = conv d) : b = d := by
  cases b; cases d; simp only [conv, Block.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h; rfl

def Row.Holds (x : ℕ → ℤ) (r : Row) : Prop :=
  r.c ≤ r.form.eval x ∧ (r.eq = true → r.form.eval x = r.c)

variable {x : ℕ → ℤ} {n L H : ℕ} {s : Bool}

theorem frameRow_holds (f : PacketSixteen.Frame x n L H s) {r : ℕ} {row : Row}
    (h : frameRow n L H s r = some row) : row.Holds x := by
  obtain ⟨⟨l0,lh,hn⟩,inc,⟨e0,e1,e2⟩,⟨c1,c2,c3,c4⟩,anc⟩ := f
  match r, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h =>
    obtain rfl := Option.some.inj h
    refine ⟨?_, ?_⟩ <;> simp [Form.eval] <;> omega
  | 6, h | 7, h =>
    simp only [frameRow] at h
    split at h
    · obtain rfl := Option.some.inj h
      obtain ⟨a1,a2⟩ := anc (by assumption)
      refine ⟨?_, ?_⟩ <;> simp [Form.eval] <;> omega
    · simp at h
  | k+8, h =>
    simp only [frameRow] at h
    split at h
    · obtain rfl := Option.some.inj h
      have := inc k (k+1) (by omega) (by assumption)
      refine ⟨?_, ?_⟩ <;> simp [Form.eval] <;> omega
    · simp at h

theorem isLong_iff (b : PacketSixteen.Block) : isLong (conv b) = true ↔ PacketSixteen.Long b := by
  simp only [isLong, conv, PacketSixteen.Long, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨of_decide_eq_true a, b, of_decide_eq_true c⟩,
    fun ⟨a,b,c⟩ => ⟨⟨decide_eq_true a, b⟩, decide_eq_true c⟩⟩

theorem blockRow_holds (f : PacketSixteen.Frame x n L H s) {a : ℤ} {b : PacketSixteen.Block}
    (q : PacketSixteen.Realizes x n L H s a b) {r : ℕ} {row : Row}
    (h : blockRow n s (conv b) r = some row) : row.Holds x := by
  obtain ⟨sh,⟨a0,a1,a2⟩,⟨p1,p2,p3,p4⟩,_,ex⟩ := q
  obtain ⟨bi,lu,uv,vh,hj,jn,-,-⟩ := sh
  have nn : n - 1 < n := by omega
  match r, h with
  | 0, h | 2, h | 3, h | 4, h =>
    obtain rfl := Option.some.inj h
    refine ⟨?_, ?_⟩ <;> simp [Form.eval, conv] <;> omega
  | 1, h =>
    obtain rfl := Option.some.inj h
    refine ⟨?_, ?_⟩ <;> cases s <;> simp [Form.eval, conv] at a2 ⊢ <;> omega
  | 5, h | 6, h | 7, h | 8, h =>
    simp only [blockRow] at h
    split at h
    · obtain rfl := Option.some.inj h
      obtain ⟨w,z,wi,jz,zn,xw,xz⟩ := ex ((isLong_iff b).mp (by assumption))
      have := f.le (Nat.zero_le w) (by omega)
      have := f.le (show w ≤ b.i - 1 by omega) (by omega)
      have := f.le (show z ≤ n - 1 by omega) nn
      have := f.le (show b.j + 1 ≤ z by omega) zn
      refine ⟨?_, ?_⟩ <;> simp [Form.eval, conv] <;> omega
    · simp at h
  | k+9, h => simp [blockRow] at h

theorem getRow_holds {P : List Block} (f : PacketSixteen.Frame x n L H s)
    (hP : ∀ b ∈ P, ∃ b', conv b' = b ∧ ∃ a, PacketSixteen.Realizes x n L H s a b')
    {r : ℕ} {row : Row} (h : getRow n L H s P r = some row) : row.Holds x := by
  unfold getRow at h
  split at h
  · exact frameRow_holds f h
  · split at h
    · rename_i b hb
      obtain ⟨b', rfl, a, q⟩ := hP b (List.mem_of_getElem? hb)
      exact blockRow_holds f q h
    · simp at h

theorem comb_sound {P : List Block} (hr : ∀ r row, getRow n L H s P r = some row → row.Holds x) :
    ∀ (ts : List (ℕ × ℤ)) (g c : ℤ) (m : ℕ) (e : Bool), comb n L H s P ts = some (g, c, m, e) →
    ∃ F : Form, g = F.eval gen ∧ m = F.mass ∧ c ≤ F.eval x ∧ (e = true → F.eval x = c)
  | [], g, c, m, e, h => by
    simp only [comb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨[], rfl, rfl, le_refl _, fun _ => rfl⟩
  | (r, l) :: ts, g, c, m, e, h => by
    simp only [comb] at h
    split at h
    · simp at h
    · rename_i row hrow
      split at h
      · rename_i hok
        split at h
        · simp at h
        · rename_i g' c' m' e' hrest
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl,rfl,rfl⟩ := h
          obtain ⟨F, hg, hm, hc, he⟩ := comb_sound hr ts g' c' m' e' hrest
          obtain ⟨h1, h2⟩ := hr r row hrow
          refine ⟨scale l row.form ++ F, ?_, ?_, ?_, ?_⟩
          · rw [Form.eval_append, Form.eval_scale, hg]; ring
          · rw [Form.mass_append, Form.mass_scale, hm]; ring
          · rw [Form.eval_append, Form.eval_scale]
            rcases Bool.or_eq_true _ _ |>.mp hok with q|q
            · rw [h2 q]; linarith
            · have := mul_le_mul_of_nonneg_left h1 (of_decide_eq_true q); linarith
          · intro t
            simp only [Bool.and_eq_true] at t
            rw [Form.eval_append, Form.eval_scale, h2 t.2, he t.1]; ring
      · simp at h

/-! ## Leaves -/

section Leaves
variable {S : Finset PacketSixteen.Block} {P : List Block}

theorem rows_hold (h : PacketSixteen.Model x n L H s S) (hP : ∀ b ∈ P, ∃ b' ∈ S, conv b' = b) :
    ∀ r row, getRow n L H s P r = some row → row.Holds x := by
  intro r row hrow
  refine getRow_holds h.frame (fun b hb => ?_) hrow
  obtain ⟨b', hb', rfl⟩ := hP b hb
  exact ⟨b', rfl, h.blocks b' hb'⟩

theorem farkas_sound (h : PacketSixteen.Model x n L H s S) (hP : ∀ b ∈ P, ∃ b' ∈ S, conv b' = b)
    {ts : List (ℕ × ℤ)} (hf : farkasOK n L H s P ts = true) : False := by
  unfold farkasOK at hf
  split at hf
  · rename_i g c m e hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨⟨g0, cpos⟩, mb⟩ := hf
    obtain ⟨F, hg, hm, hcF, -⟩ := comb_sound (rows_hold h hP) ts g c m e hc
    have := vanish (hm ▸ mb) (hg ▸ g0) x
    omega
  · simp at hf

theorem gap_sound (h : PacketSixteen.Model x n L H s S) (hP : ∀ b ∈ P, ∃ b' ∈ S, conv b' = b)
    {p q : ℕ} {den : ℤ} {ts : List (ℕ × ℤ)} (hf : gapOK n L H s P p q den ts = true) : False := by
  unfold gapOK at hf
  split at hf
  · rename_i b d g c m e hb hd hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨⟨bd, den0⟩, e1⟩, c0⟩, gz⟩, mb⟩ := hf
    obtain ⟨F, hg, hm, -, he⟩ := comb_sound (rows_hold h hP) ts g c m e hc
    have z := vanish (F := F ++ gapForm b d den) (by rw [Form.mass_append, ← hm]; exact mb)
      (by rw [Form.eval_append, ← hg]; exact gz) x
    rw [Form.eval_append, he e1, c0] at z
    obtain ⟨b', hb', rfl⟩ := hP b (List.mem_of_getElem? hb)
    obtain ⟨d', hd', rfl⟩ := hP d (List.mem_of_getElem? hd)
    simp only [gapForm, Form.eval, conv] at z
    have : den * ((x d'.u - x d'.i) - (x b'.u - x b'.i)) = 0 := by linarith
    rcases mul_eq_zero.mp this with t|t
    · exact den0 t
    · exact bd (congrArg conv (h.unique b' hb' d' hd' (by linarith)))
  · simp at hf

end Leaves

/-! ## Natural-number Farkas evaluation agrees with `comb` -/

section NatFarkas
variable {n L H : ℕ} {s : Bool}

theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nlor (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem nxor (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)

theorem gN_eq (v : ℕ) : (gN v : ℤ) = gen v := by
  rw [gN, nmul, nshl, Nat.shiftLeft_eq, one_mul, pow_mul]; norm_num; rfl

def RowN.Rel (w : RowN) (row : Row) : Prop :=
  row.form.eval gen = (w.gp : ℤ) - w.gn ∧ row.c = (w.cp : ℤ) - w.cn ∧ row.form.mass = w.ms ∧
    row.eq = w.eq


theorem frameRowN_spec {r : ℕ} {w : RowN} (h : frameRowN n L H s r = some w) :
    ∃ row, frameRow n L H s r = some row ∧ w.Rel row := by
  match r, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h =>
    simp only [frameRowN, Nat.beq, cond_true, cond_false, Option.some.injEq] at h
    subst h
    refine ⟨_, rfl, ?_⟩
    simp only [RowN.Rel, Form.eval, Form.mass, nmul, nsub, nadd, Nat.cast_mul, Nat.cast_ofNat, gN_eq] <;> norm_num <;> ring
  | 6, h | 7, h =>
    cases s <;> simp only [frameRowN, Nat.beq, cond_true, cond_false, Option.some.injEq,
      reduceCtorEq] at h
    subst h
    refine ⟨_, rfl, ?_⟩
    simp only [RowN.Rel, Form.eval, Form.mass, nmul, nsub, nadd, Nat.cast_mul, Nat.cast_ofNat, gN_eq] <;> norm_num <;> ring
  | k+8, h =>
    have e : ∀ c, c < 8 → Nat.beq (k+8) c = false := fun c hc => beq_ne (by omega)
    simp only [frameRowN, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega),
      e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), cond_false] at h
    have s7 : Nat.sub (k+8) 7 = k + 1 := by rw [nsub]; omega
    have s8 : Nat.sub (k+8) 8 = k := by rw [nsub]; omega
    rw [s7, s8] at h
    cases hb : Nat.blt (k+1) n <;> simp only [hb, cond_true, cond_false, Option.some.injEq,
      reduceCtorEq] at h
    subst h
    refine ⟨_, by simp only [frameRow]; rw [if_pos (Nat.blt_eq.mp hb)], ?_⟩
    simp only [RowN.Rel, Form.eval, Form.mass, nmul, nsub, nadd, Nat.cast_mul, Nat.cast_ofNat, gN_eq] <;> norm_num <;> ring


theorem blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

theorem beq_eq_decide' (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem isLongN_eq (b : Block) : isLongN b = isLong b := by
  simp only [isLongN, isLong, blt_eq_decide, beq_eq_decide']
  rfl

theorem blockRowN_spec {b : Block} {k : ℕ} {w : RowN} (h : blockRowN n s b k = some w) :
    ∃ row, blockRow n s b k = some row ∧ w.Rel row := by
  match k, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h =>
    simp only [blockRowN, Nat.beq, cond_true, cond_false, Option.some.injEq] at h
    subst h
    refine ⟨_, rfl, ?_⟩
    cases s <;> simp only [RowN.Rel, Form.eval, Form.mass, nmul, nsub, nadd, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, gN_eq, cond_true, cond_false] <;> norm_num <;> ring_nf
  | 5, h | 6, h | 7, h | 8, h =>
    simp only [blockRowN, Nat.beq, cond_false, isLongN_eq] at h
    cases hl : isLong b <;> simp only [hl, cond_true, cond_false, Option.some.injEq,
      reduceCtorEq] at h
    subst h
    refine ⟨_, by simp only [blockRow]; rw [if_pos hl], ?_⟩
    simp only [RowN.Rel, Form.eval, Form.mass, nmul, nsub, nadd, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, gN_eq] <;> norm_num <;> ring_nf
  | k+9, h =>
    have e : ∀ c, c < 9 → Nat.beq (k+9) c = false := fun c hc => beq_ne (by omega)
    simp only [blockRowN, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega),
      e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega),
      cond_false] at h
    cases isLongN b <;> simp at h

theorem nthB_eq (P : List Block) (q : ℕ) : nthB P q = P[q]? := by
  induction P generalizing q with
  | nil => rfl
  | cons b bs ih =>
    cases q with
    | zero => rfl
    | succ q =>
      simp only [nthB, beq_ne (Nat.succ_ne_zero q), cond_false, nsub, Nat.add_sub_cancel, ih,
        List.getElem?_cons_succ]

theorem getRowN_spec {P : List Block} {r : ℕ} {w : RowN} (h : getRowN n L H s P r = some w) :
    ∃ row, getRow n L H s P r = some row ∧ w.Rel row := by
  unfold getRowN at h
  cases hb : Nat.blt r 64
  · simp only [hb, cond_false] at h
    have hr : ¬ r < 64 := fun h' => by rw [Nat.blt_eq.mpr h'] at hb; exact absurd hb (by decide)
    have e1 : Nat.shiftRight (Nat.sub r 64) 4 = (r - 64) / 16 := by
      rw [nshr, nsub, Nat.shiftRight_eq_div_pow]
    have e2 : Nat.land (Nat.sub r 64) 15 = (r - 64) % 16 := by
      rw [nland, nsub, show (15:ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [e1, nthB_eq, e2] at h
    simp only [getRow, if_neg hr]
    cases hP : P[(r - 64) / 16]? with
    | none => rw [hP] at h; exact absurd h (by simp)
    | some b => rw [hP] at h; exact blockRowN_spec h
  · simp only [hb, cond_true] at h
    simp only [getRow, if_pos (Nat.blt_eq.mp hb)]
    exact frameRowN_spec h

def zmap (ts : List (ℕ × ℕ)) : List (ℕ × ℤ) := ts.map fun e => (e.1, unzig e.2)

theorem combN_spec {P : List Block} : ∀ {ts : List (ℕ × ℕ)} {a : Acc},
    combN n L H s P ts = some a →
    comb n L H s P (zmap ts) = some ((a.gp : ℤ) - a.gn, (a.cp : ℤ) - a.cn, a.ms, a.eq)
  | [], a, h => by
    simp only [combN, Option.some.injEq] at h; subst h; rfl
  | (r, z) :: ts, a, h => by
    simp only [combN] at h
    cases hw : getRowN n L H s P r with
    | none => rw [hw] at h; exact absurd h (by simp)
    | some w =>
    cases ha : combN n L H s P ts with
    | none => rw [hw, ha] at h; exact absurd h (by simp)
    | some a' =>
    rw [hw, ha] at h
    obtain ⟨row, hrow, gv, cv, mv, ev⟩ := getRowN_spec hw
    have ih := combN_spec ha
    simp only [zmap, List.map_cons] at ih ⊢
    simp only [comb, hrow]
    have hz : Nat.land z 1 = z % 2 := by rw [nland, Nat.and_one_is_mod]
    rw [hz] at h
    by_cases hp : z % 2 = 0
    · simp only [beq_eq_decide', hp, decide_true, cond_true, Option.some.injEq] at h
      subst h
      have hu : unzig z = ((z / 2 : ℕ) : ℤ) := by simp [unzig, hp]
      have hs : Nat.shiftRight z 1 = z / 2 := by rw [nshr, Nat.shiftRight_eq_div_pow]; try rfl
      rw [hu, if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr (Int.natCast_nonneg _)), ih]
      simp only [gv, cv, mv, ev, hs, nadd, nmul, Option.some.injEq, Prod.mk.injEq, Int.natAbs_natCast]
      exact ⟨by push_cast; ring, by push_cast; ring, trivial⟩
    · simp only [beq_eq_decide', hp, decide_false, cond_false] at h
      cases hwe : w.eq
      · simp [hwe] at h
      simp only [hwe, cond_true, Option.some.injEq] at h
      subst h
      have hu : unzig z = -(((z + 1) / 2 : ℕ) : ℤ) := by simp [unzig, hp]
      have hs : Nat.shiftRight (Nat.add z 1) 1 = (z + 1) / 2 := by
        rw [nshr, nadd, Nat.shiftRight_eq_div_pow]; try rfl
      rw [hu, if_pos (by simp [ev, hwe]), ih]
      simp only [gv, cv, mv, ev, hs, hwe, nadd, nmul, Option.some.injEq, Prod.mk.injEq,
        Int.natAbs_neg, Int.natAbs_natCast, Bool.and_true]
      exact ⟨by push_cast; ring, by push_cast; ring, trivial⟩

theorem farkasN_spec {P : List Block} {ts : List (ℕ × ℕ)}
    (h : farkasN n L H s P ts = true) : farkasOK n L H s P (zmap ts) = true := by
  unfold farkasN at h
  cases hc : combN n L H s P ts with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some a =>
    rw [hc] at h
    simp only [Bool.and_eq_true, beq_eq_decide', blt_eq_decide, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [farkasOK, combN_spec hc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨by rw [h1]; ring, by omega⟩, h3⟩

theorem gapN_spec {P : List Block} {p q den : ℕ} {ts : List (ℕ × ℕ)}
    (h : gapN n L H s P p q den ts = true) :
    gapOK n L H s P p q (den : ℤ) (zmap ts) = true := by
  unfold gapN at h
  rw [nthB_eq, nthB_eq] at h
  cases hb : P[p]? with
  | none => rw [hb] at h; exact absurd h (by simp)
  | some b =>
  cases hd : P[q]? with
  | none => rw [hb, hd] at h; exact absurd h (by simp)
  | some d =>
  cases hc : combN n L H s P ts with
  | none => rw [hb, hd, hc] at h; exact absurd h (by simp)
  | some a =>
  rw [hb, hd, hc] at h
  simp only [Bool.and_eq_true] at h
  have h1 := h.1.1.1.1.1
  have h2 := h.1.1.1.1.2
  have h3 := h.1.1.1.2
  have h4 := h.1.1.2
  have h5 := h.1.2
  have h6 := h.2
  rw [beq_eq_decide', decide_eq_true_eq] at h4 h5
  rw [blt_eq_decide, decide_eq_true_eq] at h6
  rw [beq_eq_decide', Bool.not_eq_true', decide_eq_false_iff_not] at h2
  simp only [nadd, nmul] at h5 h6
  have e5 := congrArg (fun x : ℕ => (x : ℤ)) h5
  simp only [Nat.cast_add, Nat.cast_mul, gN_eq] at e5
  simp only [gapOK, hb, hd, combN_spec hc, gapForm, Form.eval, Form.mass, Bool.and_eq_true,
    h3, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, true_and, Int.natAbs_neg,
    Int.natAbs_natCast]
  have h1' : b ≠ d := by simpa using h1
  have h2' : (den : ℤ) ≠ 0 := by exact_mod_cast h2
  and_intros <;> first | exact h1' | exact h2' | trivial | (rw [h4]; ring) | linarith


end NatFarkas

/-! ## Bits and lists -/

theorem testBit_one_shift (v w : ℕ) : (1 <<< v).testBit w = decide (v = w) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem tb_eq (C v : ℕ) : tb C v = C.testBit v := by
  unfold tb
  rw [show Nat.land (Nat.shiftRight C v) 1 = (C >>> v) % 2 from Nat.and_one_is_mod _]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (C / 2 ^ v) with h | h <;> simp [h, Nat.one_and_eq_mod_two, Nat.beq]

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, nlor, nshl, Nat.testBit_or, testBit_one_shift, Bool.or_eq_true, ih,
      decide_eq_true_eq, List.mem_cons]
    tauto

theorem testBit_xor_one (C v w : ℕ) :
    (C ^^^ (1 <<< v)).testBit w = (C.testBit w ^^ decide (v = w)) := by
  rw [Nat.testBit_xor, testBit_one_shift]

theorem readList_length : ∀ (q : ℕ) (toks ks rest : List ℕ),
    readList q toks = some (ks, rest) → ks.length = q
  | 0, toks, ks, rest, h => by simp [readList] at h; simp [← h.1]
  | q+1, [], ks, rest, h => by simp [readList] at h
  | q+1, t :: toks, ks, rest, h => by
    simp only [readList] at h
    split at h
    · rename_i l r hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [readList_length q toks l r hr]
    · simp at h

theorem liveAll_spec (f : Vtx → Bool) (C : ℕ) : ∀ (l : List Vtx) (k : ℕ), liveAll f k l C = true →
    ∀ w y, C.testBit (k + w) = true → l[w]? = some y → f y = true
  | [], _, _, w, y, _, hy => by simp at hy
  | a :: l, k, h, w, y, hC, hy => by
    simp only [liveAll, tb_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases w with
    | zero =>
      simp at hy; subst hy
      rcases h.1 with c|c
      · simp at hC; rw [hC] at c; exact absurd c (by simp)
      · exact c
    | succ w =>
      simp only [List.getElem?_cons_succ] at hy
      exact liveAll_spec f C l (k+1) h.2 w y (by rwa [show k + 1 + w = k + (w+1) by omega]) hy

theorem bif_some {c : Bool} {a b : List ℕ} (h : (bif c then some a else none) = some b) :
    c = true := by cases c <;> simp_all

theorem famCover_spec {F W nf : ℕ} : ∀ {js : List ℕ} {U : ℕ}, famCover F W nf js = some U →
    ∀ w, U.testBit w = true → ∃ j ∈ js, j < nf ∧ (adjOf F W j).testBit w = true
  | [], U, h, w, hw => by
    simp only [famCover, Option.some.injEq] at h; subst h; simp at hw
  | j :: js, U, h, w, hw => by
    simp only [famCover] at h
    cases hb : Nat.blt j nf
    · simp [hb] at h
    simp only [hb, cond_true] at h
    cases hc : famCover F W nf js with
    | none => rw [hc] at h; simp at h
    | some U' =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [nlor, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact ⟨j, List.mem_cons_self, Nat.blt_eq.mp hb, hw⟩
      · obtain ⟨j', hj', lt, hb'⟩ := famCover_spec hc w hw
        exact ⟨j', List.mem_cons_of_mem _ hj', lt, hb'⟩

theorem famOK_spec {A W F : ℕ} : ∀ (fams : List (List ℕ)) (j0 : ℕ), famOK A W F j0 fams = true →
    ∀ k cl, fams[k]? = some cl →
      adjOf F W (j0 + k) = maskOf cl ∧ ∀ i ∈ cl, adjOf A W i &&& adjOf F W (j0 + k) = 0
  | [], _, _, k, cl, hk => by simp at hk
  | c :: cs, j0, h, k, cl, hk => by
    simp only [famOK, Bool.and_eq_true, List.all_eq_true, beq_eq_decide', decide_eq_true_eq,
      nland] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨h.1.1, h.1.2⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have := famOK_spec cs (j0+1) h.2 k cl hk
      rwa [show j0 + 1 + k = j0 + (k+1) by omega] at this

theorem famsOK_spec {A W F nf : ℕ} {fams : List (List ℕ)} (h : famsOK A W F nf fams = true) :
    ∀ j < nf, ∀ i, (adjOf F W j).testBit i = true → adjOf A W i &&& adjOf F W j = 0 := by
  intro j hj i hi
  simp only [famsOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨cl, hcl⟩ : ∃ cl, fams[j]? = some cl :=
    ⟨fams[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have := famOK_spec fams 0 h.2 j cl hcl
  rw [Nat.zero_add] at this
  rw [this.1, testBit_maskOf] at hi
  exact this.2 i hi

theorem adjsOK_spec {A W : ℕ} : ∀ (l : List Vtx) (k : ℕ), adjsOK A W k l = true →
    ∀ i y, l[i]? = some y → adjOf A W (k + i) = y.adj
  | [], _, _, i, y, hy => by simp at hy
  | a :: l, k, h, i, y, hy => by
    simp only [adjsOK, Bool.and_eq_true, beq_eq_decide', decide_eq_true_eq] at h
    cases i with
    | zero => simp at hy; subst hy; exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hy
      have := adjsOK_spec l (k+1) h.2 i y hy
      rwa [show k + 1 + i = k + (i+1) by omega] at this

/-! ## Blocks of a profile -/

theorem ordB_of {i t j a b c : ℕ} (h : PacketSixteen.Ordered i t j a b c) :
    ordB i t j a b c = true := by
  obtain ⟨h1, h2⟩ := h
  unfold ordB
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.beq_eq, Bool.eq_false_iff, ne_eq]
  constructor
  · by_cases hi : i ≤ a <;> by_cases hj : j ≤ c <;> simp_all
  · by_cases hi : i ≤ a <;> by_cases hj : j ≤ c <;> by_cases ht : t = b <;> simp_all

theorem compat_of_search {n L H T : ℕ} {s : Bool} {S : Finset PacketSixteen.Block}
    (sr : PacketSixteen.Search n L H s T S) {b d : PacketSixteen.Block} (hb : b ∈ S) (hd : d ∈ S)
    (ne : b ≠ d) : compatB (conv b) (conv d) = true := by
  have tri1 (e : PacketSixteen.Block) (he : e ∈ S) : PacketSixteen.Triple S e.i e.u e.t :=
    ⟨e, he, .inl ⟨rfl, rfl, rfl⟩⟩
  have tri2 (e : PacketSixteen.Block) (he : e ∈ S) : PacketSixteen.Triple S e.s e.v e.j :=
    ⟨e, he, .inr ⟨rfl, rfl, rfl⟩⟩
  have tc {i t j a b' c : ℕ} (x : PacketSixteen.Triple S i t j) (y : PacketSixteen.Triple S a b' c) :
      tripCompat i t j a b' c = true := by
    simp only [tripCompat, Bool.and_eq_true]
    exact ⟨ordB_of (sr.order _ _ _ _ _ _ x y), ordB_of (sr.order _ _ _ _ _ _ y x)⟩
  have uL : ¬(b.i = d.i ∧ b.u = d.u) := fun ⟨p, q⟩ => ne (sr.uniqueL b hb d hd p q)
  have uR : ¬(b.v = d.v ∧ b.j = d.j) := fun ⟨p, q⟩ => ne (sr.uniqueR b hb d hd p q)
  simp only [compatB, conv, Bool.and_eq_true, Bool.not_eq_true',
    Nat.beq_eq, Bool.eq_false_iff, ne_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, tc (tri1 b hb) (tri1 d hd)⟩, tc (tri1 b hb) (tri2 d hd)⟩,
    tc (tri2 b hb) (tri1 d hd)⟩, tc (tri2 b hb) (tri2 d hd)⟩
  · by_cases p : b.i = d.i <;> simp_all
  · by_cases p : b.v = d.v <;> simp_all

theorem mem_blocksOfKey {n L H : ℕ} {s : Bool} {b : PacketSixteen.Block}
    (h : PacketSixteen.Shape n L H s b) : conv b ∈ blocksOfKey n H b.i b.u := by
  cases b with
  | mk i u t s' v j =>
  obtain ⟨bi, lu, uv, vh, hj, jn, -, sh⟩ := h
  simp only at bi lu uv vh hj jn sh ⊢
  simp only [blocksOfKey, conv, List.mem_flatMap, List.mem_range', List.mem_cons]
  refine ⟨j, ⟨j - H, by omega, by omega⟩, ?_⟩
  rcases sh with ⟨e1, e2, e3⟩ | ⟨uv', e1, e2⟩ | ⟨ut, e1, tv, i0, jn'⟩
  · exact .inl (by rw [e1, e2, e3])
  · refine .inr ⟨v, ⟨v - (u+1), by omega, by omega⟩, .inl (by rw [e1, e2])⟩
  · refine .inr ⟨v, ⟨v - (u+1), by omega, by omega⟩, .inr ?_⟩
    have : (0 < i && j + 1 < n) = true := by simp; omega
    rw [this, if_pos rfl, List.mem_map]
    exact ⟨t, List.mem_range'.mpr ⟨t - (u+1), by omega, by omega⟩, by rw [e1]⟩

theorem mem_blocksOf {p : Prof} {keys : List (ℕ × ℕ)} (hk : keysComplete p keys = true)
    {b : PacketSixteen.Block} (h : PacketSixteen.Shape p.n p.L p.H p.s b) :
    conv b ∈ blocksOf p keys := by
  have h' := h
  obtain ⟨bi, lu, uv, vh, hj, jn, st, -⟩ := h'
  simp only [keysComplete, List.all_eq_true, List.mem_range, List.mem_range'] at hk
  have := hk b.i bi b.u ⟨b.u - p.L, by omega, by omega⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  have mem : (b.i, b.u) ∈ keys := by
    rcases this with ⟨a, c⟩ | m
    · exact absurd c (st a)
    · exact m
  simp only [blocksOf, List.mem_flatMap]
  exact ⟨_, mem, mem_blocksOfKey h⟩

theorem blocksEq_map : ∀ (vs : List Vtx) (bs : List Block), blocksEq vs bs = true →
    vs.map (·.b) = bs
  | [], [], _ => rfl
  | x :: xs, b :: bs, h => by
    simp only [blocksEq, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, blocksEq_map xs bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [blocksEq] at h

theorem rowOK_spec (y : Vtx) (v : ℕ) : ∀ (l : List Vtx) (w0 : ℕ), rowOK y v w0 l = true →
    ∀ w z, l[w]? = some z → pairOK y v (w0 + w) z = true
  | [], _, _, w, z, hz => by simp at hz
  | a :: l, w0, h, w, z, hz => by
    simp only [rowOK, Bool.and_eq_true] at h
    cases w with
    | zero => simp at hz; subst hz; simpa using h.1
    | succ w =>
      simp only [List.getElem?_cons_succ] at hz
      have := rowOK_spec y v l (w0+1) h.2 w z hz
      rwa [show w0 + 1 + w = w0 + (w+1) by omega] at this

theorem tableOK_spec : ∀ (l : List Vtx) (k : ℕ), tableOK k l = true →
    ∀ v w y z, v < w → l[v]? = some y → l[w]? = some z → pairOK y (k + v) (k + w) z = true
  | [], _, _, v, w, y, z, _, hy, _ => by simp at hy
  | a :: l, k, h, v, w, y, z, vw, hy, hz => by
    simp only [tableOK, Bool.and_eq_true] at h
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    simp only [List.getElem?_cons_succ] at hz
    cases v with
    | zero =>
      simp at hy; subst hy
      have := rowOK_spec a k l (k+1) h.1 w' z hz
      rwa [show k + 1 + w' = k + (w'+1) by omega] at this
    | succ v =>
      simp only [List.getElem?_cons_succ] at hy
      have := tableOK_spec l (k+1) h.2 v w' y z (by omega) hy hz
      rwa [show k + 1 + w' = k + (w'+1) by omega, show k + 1 + v = k + (v+1) by omega] at this

/-- Blocks of `S` outside `P` that `g` separates number at most `t.card`. -/
theorem count_gen {S : Finset PacketSixteen.Block} {P : List Block} {t : Finset ℕ}
    (g : PacketSixteen.Block → ℕ)
    (inj : ∀ b ∈ S, ∀ d ∈ S, conv b ∉ P → conv d ∉ P → g b = g d → b = d)
    (hg : ∀ b ∈ S, conv b ∉ P → g b ∈ t) : S.card ≤ P.length + t.card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun b => conv b ∈ P)]
  have c1 : (S.filter (fun b => conv b ∈ P)).card ≤ P.length := by
    refine le_trans (Finset.card_le_card_of_injOn conv (t := P.toFinset) ?_ ?_)
      (List.toFinset_card_le P)
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      simpa using hb.2
    · intro b _ d _ h; exact conv_inj h
  have c2 : (S.filter (fun b => conv b ∉ P)).card ≤ t.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      exact hg b hb.1 hb.2
    · intro b hb d hd h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb hd
      exact inj b hb.1 d hd.1 hb.2 hd.2 h
  omega

/-! ## The tree walk -/

section Walk
variable (p : Prof) (vs : List Vtx) (vt : VT) (A W F nf : ℕ) (x : ℕ → ℤ)
  (S : Finset PacketSixteen.Block)

structure Ctx : Prop where
  model : PacketSixteen.Model x p.n p.L p.H p.s S
  search : PacketSixteen.Search p.n p.L p.H p.s p.T S
  small : p.n ≤ 64
  table : ∀ v w y z, v < w → vs[v]? = some y → vs[w]? = some z → pairOK y v w z = true
  tree : ∀ i, i < vs.length → vt.get i = vs[i]?
  adjs : ∀ i y, vs[i]? = some y → adjOf A W i = y.adj
  fam : ∀ j < nf, ∀ i, (adjOf F W j).testBit i = true → adjOf A W i &&& adjOf F W j = 0

/-- Every chosen block is in `S`, and every block of `S` not yet chosen is live in `C`. -/
def Inv (P : List Block) (C : ℕ) : Prop :=
  (∀ b ∈ P, ∃ b' ∈ S, conv b' = b) ∧
  (∀ b ∈ S, conv b ∉ P → ∃ w y, C.testBit w = true ∧ vs[w]? = some y ∧ y.b = conv b) ∧
  (∀ w, C.testBit w = true → w < vs.length)

def Closed (st : St) : Prop := Inv vs S st.P st.C → False

variable {p vs vt A W F nf x S}

theorem Ctx.keyL_inj (cx : Ctx p vs vt A W F nf x S) :
    ∀ b ∈ S, ∀ d ∈ S, keyL (conv b) = keyL (conv d) → b = d := by
  intro b hb d hd h
  have sb := (cx.search.shape b hb)
  have sd := (cx.search.shape d hd)
  have := cx.small
  simp only [keyL, conv] at h
  obtain ⟨_, _, _, _, _, _, _⟩ := sb
  obtain ⟨_, _, _, _, _, _, _⟩ := sd
  exact cx.search.uniqueL b hb d hd (by omega) (by omega)

theorem Ctx.keyR_inj (cx : Ctx p vs vt A W F nf x S) :
    ∀ b ∈ S, ∀ d ∈ S, keyR (conv b) = keyR (conv d) → b = d := by
  intro b hb d hd h
  have sb := (cx.search.shape b hb)
  have sd := (cx.search.shape d hd)
  have := cx.small
  simp only [keyR, conv] at h
  obtain ⟨_, _, _, _, _, _, _⟩ := sb
  obtain ⟨_, _, _, _, _, _, _⟩ := sd
  exact cx.search.uniqueR b hb d hd (by omega) (by omega)

/-- Two distinct blocks of `S` at vertices `v` and `w` list each other. -/
theorem Ctx.adj (cx : Ctx p vs vt A W F nf x S) {b d : PacketSixteen.Block} (hb : b ∈ S) (hd : d ∈ S)
    (ne : b ≠ d) {v w : ℕ} {y z : Vtx} (hy : vs[v]? = some y) (hyb : y.b = conv b)
    (hz : vs[w]? = some z) (hzb : z.b = conv d) : y.adj.testBit w = true := by
  have c1 := compat_of_search cx.search hb hd ne
  have c2 := compat_of_search cx.search hd hb (Ne.symm ne)
  rcases lt_trichotomy v w with t|t|t
  · have pr := cx.table v w y z t hy hz
    simp only [pairOK, tb_eq, hzb, hyb, c2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at pr
    exact pr.1
  · subst t; rw [hy] at hz; cases hz; exact absurd (conv_inj (hyb.symm.trans hzb)) ne
  · have pr := cx.table w v z y t hz hy
    simp only [pairOK, tb_eq, hzb, hyb, c1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at pr
    exact pr.2

theorem dfs_sound (cx : Ctx p vs vt A W F nf x S) {subs : List St}
    (hsubs : ∀ (j : ℕ) (st : St), subs[j]? = some st → Closed vs S st) :
    ∀ (fuel : ℕ) (P : List Block) (C : ℕ) (toks toks' : List ℕ),
      dfs p vs vt A W F nf subs fuel P C toks = some toks' → Inv vs S P C → False
  | 0, _, _, _, _, h, _ => by simp [dfs] at h
  | _+1, _, _, [], _, h, _ => by simp [dfs] at h
  | fuel+1, P, C, tok :: toks, toks', h, inv => by
    obtain ⟨iP, iC, iB⟩ := inv
    have card := cx.search.count
    simp only [dfs] at h
    cases h0 : Nat.beq tok 0
    case true =>
      simp only [h0, cond_true] at h
      -- branch on a live vertex: with it, then without it
      split at h
      · rename_i v toks1
        cases hCv' : tb C v
        · simp [hCv'] at h
        simp only [hCv', cond_true] at h
        have hCv : C.testBit v = true := by rw [← tb_eq]; exact hCv'
        split at h
        · rename_i y hvt
          have hvy : vs[v]? = some y := by rw [← cx.tree v (iB v hCv)]; exact hvt
          split at h
          · rename_i t1 hwith
            rw [cx.adjs v y hvy, nland] at hwith
            rw [nxor, nshl] at h
            by_cases hy : ∃ b' ∈ S, conv b' = y.b
            · obtain ⟨yb, hyb, hyc⟩ := hy
              refine dfs_sound cx hsubs fuel _ _ _ _ hwith ⟨?_, ?_, ?_⟩
              · intro b hb
                rcases List.mem_cons.mp hb with rfl|m
                · exact ⟨yb, hyb, hyc⟩
                · exact iP b m
              · intro b hb hP
                have hP' : conv b ∉ P := fun m => hP (List.mem_cons_of_mem _ m)
                have hne : conv b ≠ y.b := fun e => hP (e ▸ List.mem_cons_self)
                obtain ⟨w, z, hCw, hz, hzb⟩ := iC b hb hP'
                have ad := cx.adj hyb hb (fun e => hne (by rw [← hyc, e])) hvy hyc.symm hz hzb
                exact ⟨w, z, by rw [Nat.testBit_and, hCw, ad]; rfl, hz, hzb⟩
              · intro w hw
                rw [Nat.testBit_and, Bool.and_eq_true] at hw
                exact iB w hw.1
            · refine dfs_sound cx hsubs fuel _ _ _ _ h ⟨iP, ?_, ?_⟩
              · intro b hb hP
                obtain ⟨w, z, hCw, hz, hzb⟩ := iC b hb hP
                refine ⟨w, z, ?_, hz, hzb⟩
                rw [testBit_xor_one, hCw]
                by_cases e : v = w
                · subst e; rw [hvy] at hz; cases hz; exact absurd ⟨b, hb, hzb.symm⟩ hy
                · simp [e]
              · intro w hw
                rw [testBit_xor_one] at hw
                by_cases e : v = w
                · subst e; rw [hCv] at hw; exact absurd hw (by simp)
                · simp [e] at hw; exact iB w hw
          · simp at h
        · simp at h
      · simp at h
    simp only [h0, cond_false] at h
    cases h3 : Nat.beq tok 3
    case true =>
      simp only [h3, cond_true] at h
      -- a Farkas leaf
      split at h
      · split at h
        · rename_i ts toks2 _
          exact farkas_sound cx.model iP (farkasN_spec (bif_some h))
        · simp at h
      · simp at h
    simp only [h3, cond_false] at h
    cases h7 : Nat.beq tok 7
    case true =>
      simp only [h7, cond_true] at h
      -- a colouring leaf: independent family sets cover the live candidates
      split at h
      · rename_i q _
        split at h
        · rename_i js rest2 hrl
          have len := readList_length _ _ _ _ hrl
          split at h
          · rename_i U hU
            have hc := bif_some h
            simp only [Bool.and_eq_true, blt_eq_decide, beq_eq_decide', decide_eq_true_eq, nadd,
              nland] at hc
            obtain ⟨hlt, hcov⟩ := hc
            have cov : ∀ w, C.testBit w = true → ∃ j ∈ js, j < nf ∧ (adjOf F W j).testBit w = true := by
              intro w hw
              apply famCover_spec hU w
              have := congrArg (fun t => t.testBit w) hcov
              simp only [Nat.testBit_and, hw, Bool.true_and] at this
              exact this
            classical
            let R : PacketSixteen.Block → ℕ → Prop := fun b i =>
              i < js.length ∧ ∃ w y j, C.testBit w = true ∧ vs[w]? = some y ∧ y.b = conv b ∧
                js[i]? = some j ∧ j < nf ∧ (adjOf F W j).testBit w = true
            have ex : ∀ b ∈ S, conv b ∉ P → ∃ i, R b i := by
              intro b hb hP
              obtain ⟨w, y, hCw, hy, hyb⟩ := iC b hb hP
              obtain ⟨j, hj, jn, hw⟩ := cov w hCw
              obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hj
              have il : i < js.length := by
                by_contra c; rw [List.getElem?_eq_none (by omega)] at hi; exact absurd hi (by simp)
              exact ⟨i, il, w, y, j, hCw, hy, hyb, hi, jn, hw⟩
            let g : PacketSixteen.Block → ℕ := fun b => if e : ∃ i, R b i then e.choose else 0
            have gR : ∀ b ∈ S, conv b ∉ P → R b (g b) := by
              intro b hb hP
              have e := ex b hb hP
              simp only [g, dif_pos e]
              exact e.choose_spec
            have := count_gen (t := Finset.range js.length) (P := P) g
              (fun b hb d hd hbP hdP e => by
                by_contra ne
                obtain ⟨-, w, y, j, -, hy, hyb, hj, jn, hw⟩ := gR b hb hbP
                obtain ⟨-, w', z, j', -, hz, hzb, hj', -, hw'⟩ := gR d hd hdP
                rw [e, hj'] at hj
                have hjj : j' = j := Option.some.inj hj
                rw [hjj] at hw'
                have hi := cx.fam j jn w hw
                rw [cx.adjs w y hy] at hi
                have ad := cx.adj hb hd ne hy hyb hz hzb
                have := congrArg (fun t => t.testBit w') hi
                simp only [Nat.testBit_and, ad, hw', Nat.zero_testBit] at this
                exact absurd this (by simp))
              (fun b hb hP => Finset.mem_range.mpr (gR b hb hP).1)
            simp at this
            omega
          · simp at h
        · simp at h
      · simp at h
    simp only [h7, cond_false] at h
    cases h5 : Nat.beq tok 5
    case true =>
      simp only [h5, cond_true] at h
      -- a reference to a separately checked piece
      split at h
      · rename_i j _
        have href := bif_some h
        unfold refOK at href
        split at href
        · rename_i st hst
          simp only [Bool.and_eq_true, beq_iff_eq] at href
          obtain ⟨e1, e2⟩ := href
          apply hsubs j st hst
          rw [e1, e2]
          exact ⟨iP, iC, iB⟩
        · simp at href
      · simp at h
    simp only [h5, cond_false] at h
    cases h12 : (Nat.beq tok 1 || Nat.beq tok 2)
    case true =>
      simp only [h12, cond_true] at h
      -- a counting leaf on left or right keys
      split at h
      · split at h
        · rename_i ks rest2 hrl
          have len := readList_length _ _ _ _ hrl
          have hc := bif_some h
          simp only [Bool.and_eq_true, blt_eq_decide, decide_eq_true_eq, nadd] at hc
          have live := liveAll_spec _ C vs 0 hc.2
          have key : ∀ b ∈ S, conv b ∉ P →
              (maskOf ks).testBit (sideKey (Nat.beq tok 1) (conv b)) = true := by
            intro b hb hP
            obtain ⟨w, z, hCw, hz, hzb⟩ := iC b hb hP
            have := live w z (by simpa using hCw) hz
            rwa [hzb, tb_eq] at this
          by_cases t1 : Nat.beq tok 1 = true
          · have := count_gen (t := ks.toFinset) (P := P) (fun b => keyL (conv b))
              (fun b hb d hd _ _ e => cx.keyL_inj b hb d hd e)
              (fun b hb hP => by
                have k := key b hb hP; rw [sideKey, if_pos t1, testBit_maskOf] at k; simpa using k)
            have := List.toFinset_card_le ks
            omega
          · have := count_gen (t := ks.toFinset) (P := P) (fun b => keyR (conv b))
              (fun b hb d hd _ _ e => cx.keyR_inj b hb d hd e)
              (fun b hb hP => by
                have k := key b hb hP; rw [sideKey, if_neg t1, testBit_maskOf] at k; simpa using k)
            have := List.toFinset_card_le ks
            omega
        · simp at h
      · simp at h
    simp only [h12, cond_false] at h
    cases h6 : Nat.beq tok 6
    case true =>
      simp only [h6, cond_true] at h
      -- no candidates left
      have hc := bif_some h
      simp only [Bool.and_eq_true, beq_eq_decide', blt_eq_decide, decide_eq_true_eq] at hc
      obtain ⟨c0, lt⟩ := hc
      have := count_gen (t := ∅) (P := P) (fun _ => 0) (fun b _ d _ hb _ _ => by
          obtain ⟨w, _, hw, _, _⟩ := iC b ‹_› hb
          rw [c0, Nat.zero_testBit] at hw
          exact absurd hw (by simp))
        (fun b hb hP => by
          obtain ⟨w, _, hw, _, _⟩ := iC b hb hP
          rw [c0, Nat.zero_testBit] at hw
          exact absurd hw (by simp))
      simp at this
      omega
    simp only [h6, cond_false] at h
    cases h4 : Nat.beq tok 4
    case true =>
      simp only [h4, cond_true] at h
      -- an equal-step leaf
      split at h
      · split at h
        · exact gap_sound cx.model iP (gapN_spec (bif_some h))
        · simp at h
      · simp at h
    simp only [h4, cond_false] at h
    simp at h

theorem pieces_closed (cx : Ctx p vs vt A W F nf x S) {subs : List St}
    (hp : ∀ j < subs.length, ∃ d, pieceOK p vs vt A W F nf subs j d = true) :
    ∀ (j : ℕ) (st : St), subs[j]? = some st → Closed vs S st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro st hst inv
    have hj : j < subs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hst
      exact absurd hst (by simp)
    obtain ⟨d, hd⟩ := hp j hj
    unfold pieceOK at hd
    rw [hst] at hd
    simp only [Option.isSome_iff_exists] at hd
    obtain ⟨t, ht⟩ := hd
    refine dfs_sound cx (subs := subs.take j) ?_ _ _ _ _ _ ht inv
    intro i st' hi
    rw [List.getElem?_take] at hi
    split_ifs at hi with lt
    exact ih i lt st' hi

end Walk

/-- One profile's certificate rules out every packet with that profile. -/
theorem profile_sound {p : Prof} {keys : List (ℕ × ℕ)} {vs : List Vtx} {subs : List St}
    {dr : List ℕ} (small : p.n ≤ 64) {vt : VT} {A W F nf : ℕ} {fams : List (List ℕ)}
    (hv : vtxsOK p keys vs vt = true) (ha : adjsOK A W 0 vs = true)
    (hf : famsOK A W F nf fams = true)
    (hp : ∀ j < subs.length, ∃ d, pieceOK p vs vt A W F nf subs j d = true)
    (hr : rootOK p vs vt A W F nf subs dr = true)
    {x : ℕ → ℤ} {S : Finset PacketSixteen.Block}
    (model : PacketSixteen.Model x p.n p.L p.H p.s S)
    (search : PacketSixteen.Search p.n p.L p.H p.s p.T S) : False := by
  simp only [vtxsOK, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hk, hb⟩, ht⟩, htr⟩ := hv
  have hmap := blocksEq_map _ _ hb
  have cx : Ctx p vs vt A W F nf x S := ⟨model, search, small, fun v w y z vw hy hz => by
    simpa using tableOK_spec vs 0 ht v w y z vw hy hz, fun i hi => by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at htr
    exact htr i hi, fun i y hy => by simpa using adjsOK_spec vs 0 ha i y hy,
    famsOK_spec hf⟩
  unfold rootOK at hr
  simp only [Option.isSome_iff_exists] at hr
  obtain ⟨t, ht'⟩ := hr
  refine dfs_sound cx (pieces_closed cx hp) _ _ _ _ _ ht' ⟨by simp, ?_, fun w hw => ?_⟩
  swap
  · rw [Nat.testBit_two_pow_sub_one] at hw; simpa using hw
  intro b hbS _
  have hm : conv b ∈ vs.map (·.b) := by rw [hmap]; exact mem_blocksOf hk (search.shape b hbS)
  obtain ⟨y, hy, hyb⟩ := List.mem_map.mp hm
  obtain ⟨w, hw⟩ := List.mem_iff_getElem?.mp hy
  have wl : w < vs.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hw
    exact absurd hw (by simp)
  refine ⟨w, y, ?_, hw, hyb⟩
  rw [Nat.testBit_two_pow_sub_one]; simpa using wl

end KernelTree

namespace KernelTree

/-- The left-key count bound: it settles every profile where few left keys exist. -/
theorem search_le_left {n L H T : ℕ} {s : Bool} {S : Finset PacketSixteen.Block}
    (sr : PacketSixteen.Search n L H s T S) : T ≤ L * (H - L - if s then 1 else 0) := by
  rw [← sr.count]
  have hc : ((Finset.range L) ×ˢ (Finset.Ico L (H - if s then 1 else 0))).card =
      L * (H - L - if s then 1 else 0) := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Ico]; congr 1; split <;> omega
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun b => (b.i, b.u))
  · intro b hb
    obtain ⟨bi, lu, uv, vh, -, -, st, -⟩ := sr.shape b hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio,
      Finset.coe_Ico, Set.mem_Ico]
    refine ⟨bi, lu, ?_⟩
    cases s
    · simp; omega
    · have := st rfl; simp; omega
  · intro b hb d hd h
    simp only [Prod.mk.injEq] at h
    exact sr.uniqueL b hb d hd h.1 h.2

/-- The right-key count bound. -/
theorem search_le_right {n L H T : ℕ} {s : Bool} {S : Finset PacketSixteen.Block}
    (sr : PacketSixteen.Search n L H s T S) : T ≤ (H - L) * (n - H) := by
  rw [← sr.count]
  have hc : ((Finset.Ico L H) ×ˢ (Finset.Ico H n)).card = (H - L) * (n - H) := by
    rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun b => (b.v, b.j))
  · intro b hb
    obtain ⟨-, lu, uv, vh, hj, jn, -, -⟩ := sr.shape b hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Set.mem_Ico]
    exact ⟨⟨by omega, vh⟩, hj, jn⟩
  · intro b hb d hd h
    simp only [Prod.mk.injEq] at h
    exact sr.uniqueR b hb d hd h.1 h.2

end KernelTree
#print axioms KernelTree.dfs_sound
#print axioms KernelTree.profile_sound
#print axioms KernelTree.search_le_left
#print axioms KernelTree.search_le_right
