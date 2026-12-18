import TreeDefs
import PacketClosure
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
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

/-! ## Bits and lists -/

theorem testBit_one_shift (v w : ℕ) : (1 <<< v).testBit w = decide (v = w) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, Nat.testBit_or, testBit_one_shift, Bool.or_eq_true, ih,
      decide_eq_true_eq, List.mem_cons]
    tauto

theorem testBit_xor_one (C v w : ℕ) :
    (C ^^^ (1 <<< v)).testBit w = (C.testBit w ^^ decide (v = w)) := by
  rw [Nat.testBit_xor, testBit_one_shift]

theorem testBit_clearIf (K C2 m key w : ℕ) (hw : w ≠ key) :
    (clearIf K C2 m key).testBit w = K.testBit w := by
  unfold clearIf
  split
  · rw [testBit_xor_one]; simp [Ne.symm hw]
  · rfl

theorem clearIf_keep (K C2 m key : ℕ) (hK : K.testBit key = true) (hc : C2 &&& m ≠ 0) :
    (clearIf K C2 m key).testBit key = true := by
  unfold clearIf
  split
  · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h.1 hc
  · exact hK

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

theorem drop_cons {α : Type} {vs : List α} {k : ℕ} {y : α} {ys : List α}
    (h : vs.drop k = y :: ys) : vs[k]? = some y ∧ ys = vs.drop (k+1) := by
  constructor
  · have := congrArg (fun l => l[0]?) h
    simpa [List.getElem?_drop] using this
  · have := congrArg List.tail h
    simpa [List.tail_drop] using this.symm

theorem seek_spec {vs : List Vtx} : ∀ (rest : List Vtx) (k : ℕ) (C v : ℕ) (y : Vtx)
    (rest' : List Vtx), seek k rest C = some (v, y, rest') → rest = vs.drop k →
    k ≤ v ∧ vs[v]? = some y ∧ rest' = vs.drop (v+1) ∧ C.testBit v = true ∧
      ∀ w, k ≤ w → w < v → C.testBit w = false
  | [], k, C, v, y, rest', h, _ => by simp [seek] at h
  | z :: zs, k, C, v, y, rest', h, hr => by
    obtain ⟨hz, hzs⟩ := drop_cons hr.symm
    simp only [seek] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨le_refl _, hz, hzs, hb, fun w a b => absurd b (by omega)⟩
    · rename_i hb
      obtain ⟨a, b, c, d, e⟩ := seek_spec zs (k+1) C v y rest' h hzs
      refine ⟨by omega, b, c, d, fun w hw hv => ?_⟩
      rcases Nat.eq_or_lt_of_le hw with rfl|hw
      · simpa using hb
      · exact e w hw hv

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

theorem rowOK_spec (y : Vtx) : ∀ (l : List Vtx) (w0 : ℕ), rowOK y w0 l = true →
    ∀ w z, l[w]? = some z → pairOK y (w0 + w) z.b = true
  | [], _, _, w, z, hz => by simp at hz
  | a :: l, w0, h, w, z, hz => by
    simp only [rowOK, Bool.and_eq_true] at h
    cases w with
    | zero => simp at hz; subst hz; simpa using h.1
    | succ w =>
      simp only [List.getElem?_cons_succ] at hz
      have := rowOK_spec y l (w0+1) h.2 w z hz
      rwa [show w0 + 1 + w = w0 + (w+1) by omega] at this

theorem tableOK_spec : ∀ (l : List Vtx) (k : ℕ), tableOK k l = true →
    ∀ v w y z, v < w → l[v]? = some y → l[w]? = some z → pairOK y (k + w) z.b = true
  | [], _, _, v, w, y, z, _, hy, _ => by simp at hy
  | a :: l, k, h, v, w, y, z, vw, hy, hz => by
    simp only [tableOK, Bool.and_eq_true] at h
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    simp only [List.getElem?_cons_succ] at hz
    cases v with
    | zero =>
      simp at hy; subst hy
      have := rowOK_spec a l (k+1) h.1 w' z hz
      rwa [show k + 1 + w' = k + (w'+1) by omega] at this
    | succ v =>
      simp only [List.getElem?_cons_succ] at hy
      have := tableOK_spec l (k+1) h.2 v w' y z (by omega) hy hz
      rwa [show k + 1 + w' = k + (w'+1) by omega] at this

theorem count_bound {S : Finset PacketSixteen.Block} {P : List Block} {f : Block → ℕ} {K : ℕ}
    {ks : List ℕ} (inj : ∀ b ∈ S, ∀ d ∈ S, f (conv b) = f (conv d) → b = d)
    (hK : ∀ b ∈ S, conv b ∉ P → K.testBit (f (conv b)) = true)
    (hm : K &&& maskOf ks = K) : S.card ≤ P.length + ks.length := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun b => conv b ∈ P)]
  have c1 : (S.filter (fun b => conv b ∈ P)).card ≤ P.length := by
    refine le_trans (Finset.card_le_card_of_injOn conv (t := P.toFinset) ?_ ?_)
      (List.toFinset_card_le P)
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      simpa using hb.2
    · intro b _ d _ h; exact conv_inj h
  have c2 : (S.filter (fun b => conv b ∉ P)).card ≤ ks.length := by
    refine le_trans (Finset.card_le_card_of_injOn (fun b => f (conv b)) (t := ks.toFinset) ?_ ?_)
      (List.toFinset_card_le ks)
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      have t := hK b hb.1 hb.2
      have u : (K &&& maskOf ks).testBit (f (conv b)) = true := by rw [hm]; exact t
      rw [Nat.testBit_and, Bool.and_eq_true] at u
      simpa using (testBit_maskOf ks _).mp u.2
    · intro b hb d hd h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb hd
      exact inj b hb.1 d hd.1 h
  omega

theorem cover_bound {S : Finset PacketSixteen.Block} {P : List Block} {ls rs : List ℕ}
    (il : ∀ b ∈ S, ∀ d ∈ S, keyL (conv b) = keyL (conv d) → b = d)
    (ir : ∀ b ∈ S, ∀ d ∈ S, keyR (conv b) = keyR (conv d) → b = d)
    (hc : ∀ b ∈ S, conv b ∉ P → keyL (conv b) ∈ ls ∨ keyR (conv b) ∈ rs) :
    S.card ≤ P.length + ls.length + rs.length := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun b => conv b ∈ P)]
  let U := S.filter (fun b => conv b ∉ P)
  change _ + U.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := U) (fun b => keyL (conv b) ∈ ls)]
  have c1 : (S.filter (fun b => conv b ∈ P)).card ≤ P.length := by
    refine le_trans (Finset.card_le_card_of_injOn conv (t := P.toFinset) ?_ ?_)
      (List.toFinset_card_le P)
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      simpa using hb.2
    · intro b _ d _ h; exact conv_inj h
  have c2 : (U.filter (fun b => keyL (conv b) ∈ ls)).card ≤ ls.length := by
    refine le_trans (Finset.card_le_card_of_injOn (fun b => keyL (conv b)) (t := ls.toFinset) ?_ ?_)
      (List.toFinset_card_le ls)
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      simpa using hb.2
    · intro b hb d hd h
      simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hb hd
      exact il b hb.1.1 d hd.1.1 h
  have c3 : (U.filter (fun b => ¬keyL (conv b) ∈ ls)).card ≤ rs.length := by
    refine le_trans (Finset.card_le_card_of_injOn (fun b => keyR (conv b)) (t := rs.toFinset) ?_ ?_)
      (List.toFinset_card_le rs)
    · intro b hb
      simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hb
      simpa using (hc b hb.1.1 hb.1.2).resolve_left hb.2
    · intro b hb d hd h
      simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hb hd
      exact ir b hb.1.1 d hd.1.1 h
  omega

theorem coverOK_spec {ML MR C : ℕ} : ∀ (ys : List Vtx) (k w : ℕ) (y : Vtx),
    coverOK ML MR C k ys = true → ys[w]? = some y → C.testBit (k+w) = true →
    ML.testBit (keyL y.b) = true ∨ MR.testBit (keyR y.b) = true
  | [], _, _, _, _, hy, _ => by simp at hy
  | z :: zs, k, 0, y, hc, hy, hw => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    subst y
    simp only [Nat.add_zero] at hw
    simpa [coverOK, hw] using (Bool.and_eq_true_iff.mp hc).1
  | z :: zs, k, w+1, y, hc, hy, hw => by
    exact coverOK_spec zs (k+1) w y (Bool.and_eq_true_iff.mp hc).2 (by simpa using hy)
      (by rwa [show k+1+w = k+(w+1) by omega])

/-! ## The tree walk -/

section Walk
variable (p : Prof) (vs : List Vtx) (x : ℕ → ℤ) (S : Finset PacketSixteen.Block)

structure Ctx : Prop where
  model : PacketSixteen.Model x p.n p.L p.H p.s S
  search : PacketSixteen.Search p.n p.L p.H p.s p.T S
  small : p.n ≤ 64
  table : ∀ v w y z, v < w → vs[v]? = some y → vs[w]? = some z → pairOK y w z.b = true

def Inv (k : ℕ) (P : List Block) (C KL KR : ℕ) : Prop :=
  (∀ b ∈ P, ∃ b' ∈ S, conv b' = b) ∧
  (∀ b ∈ S, conv b ∉ P → ∃ w y, k ≤ w ∧ C.testBit w = true ∧ vs[w]? = some y ∧ y.b = conv b) ∧
  (∀ b ∈ S, conv b ∉ P → KL.testBit (keyL (conv b)) = true ∧ KR.testBit (keyR (conv b)) = true)

def Closed (st : St) : Prop := Inv vs S st.k st.P st.C st.KL st.KR → False

variable {p vs x S}

theorem Ctx.keyL_inj (cx : Ctx p vs x S) :
    ∀ b ∈ S, ∀ d ∈ S, keyL (conv b) = keyL (conv d) → b = d := by
  intro b hb d hd h
  have sb := (cx.search.shape b hb)
  have sd := (cx.search.shape d hd)
  have := cx.small
  simp only [keyL, conv] at h
  obtain ⟨_, _, _, _, _, _, _⟩ := sb
  obtain ⟨_, _, _, _, _, _, _⟩ := sd
  exact cx.search.uniqueL b hb d hd (by omega) (by omega)

theorem Ctx.keyR_inj (cx : Ctx p vs x S) :
    ∀ b ∈ S, ∀ d ∈ S, keyR (conv b) = keyR (conv d) → b = d := by
  intro b hb d hd h
  have sb := (cx.search.shape b hb)
  have sd := (cx.search.shape d hd)
  have := cx.small
  simp only [keyR, conv] at h
  obtain ⟨_, _, _, _, _, _, _⟩ := sb
  obtain ⟨_, _, _, _, _, _, _⟩ := sd
  exact cx.search.uniqueR b hb d hd (by omega) (by omega)

theorem dfs_sound (cx : Ctx p vs x S) {subs : List St}
    (hsubs : ∀ (j : ℕ) (st : St), subs[j]? = some st → Closed vs S st) :
    ∀ (fuel k : ℕ) (rest : List Vtx) (P : List Block) (C KL KR : ℕ) (toks toks' : List ℕ),
      dfs p subs fuel k rest P C KL KR toks = some toks' →
      rest = vs.drop k → Inv vs S k P C KL KR → False
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by simp [dfs] at h
  | _+1, _, _, _, _, _, _, [], _, h, _, _ => by simp [dfs] at h
  | fuel+1, k, rest, P, C, KL, KR, tok :: toks, toks', h, hr, inv => by
    obtain ⟨iP, iC, iK⟩ := inv
    simp only [dfs] at h
    by_cases h5 : (tok == 5) = true
    · rw [if_pos h5] at h
      -- a reference to a separately checked piece
      split at h
      · split at h
        · rename_i j _ href
          unfold refOK at href
          split at href
          · rename_i st hst
            simp only [stEq, Bool.and_eq_true, beq_iff_eq] at href
            obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := href
            apply hsubs j st hst
            rw [e1, e2, e3, e4, e5]
            exact ⟨iP, iC, iK⟩
          · simp at href
        · simp at h
      · simp at h
    rw [if_neg h5] at h
    by_cases h0 : (tok == 0) = true
    · rw [if_pos h0] at h
      -- branch on the lowest live vertex
      split at h
      · simp at h
      · rename_i v y rest' hseek
        obtain ⟨kv, hvy, hrest', hCv, hmin⟩ := seek_spec rest k C v y rest' hseek hr
        -- every surviving block of S sits above v
        have above : ∀ b ∈ S, conv b ∉ P → conv b ≠ y.b →
            ∃ w z, v < w ∧ C.testBit w = true ∧ vs[w]? = some z ∧ z.b = conv b := by
          intro b hb hP hne
          obtain ⟨w, z, kw, hCw, hz, hzb⟩ := iC b hb hP
          refine ⟨w, z, ?_, hCw, hz, hzb⟩
          rcases lt_trichotomy w v with t|t|t
          · rw [hmin w kw t] at hCw; exact absurd hCw (by simp)
          · subst t; rw [hvy] at hz; cases hz; exact absurd hzb.symm hne
          · exact t
        split at h
        · simp at h
        · rename_i t1 hwith
          by_cases hy : ∃ b' ∈ S, conv b' = y.b
          · obtain ⟨yb, hyb, hyc⟩ := hy
            refine dfs_sound cx hsubs fuel (v+1) rest' (y.b :: P) _ _ _ toks t1 hwith hrest' ⟨?_, ?_, ?_⟩
            · intro b hb
              rcases List.mem_cons.mp hb with rfl|m
              · exact ⟨yb, hyb, hyc⟩
              · exact iP b m
            · intro b hb hP
              have hP' : conv b ∉ P := fun m => hP (List.mem_cons_of_mem _ m)
              have hne : conv b ≠ y.b := fun e => hP (e ▸ List.mem_cons_self)
              obtain ⟨w, z, vw, hCw, hz, hzb⟩ := above b hb hP' hne
              have pr := cx.table v w y z vw hvy hz
              have cp : compatB y.b z.b = true := by
                rw [← hyc, hzb]
                exact compat_of_search cx.search hyb hb (fun e => hne (by rw [← hyc, e]))
              simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, cp, Bool.not_true,
                Bool.false_eq_true, or_false] at pr
              refine ⟨w, z, by omega, ?_, hz, hzb⟩
              rw [Nat.testBit_and, hCw, pr.1.1.1.1]; rfl
            · intro b hb hP
              have hP' : conv b ∉ P := fun m => hP (List.mem_cons_of_mem _ m)
              have hne : conv b ≠ y.b := fun e => hP (e ▸ List.mem_cons_self)
              obtain ⟨w, z, vw, hCw, hz, hzb⟩ := above b hb hP' hne
              have pr := cx.table v w y z vw hvy hz
              have cp : compatB y.b z.b = true := by
                rw [← hyc, hzb]
                exact compat_of_search cx.search hyb hb (fun e => hne (by rw [← hyc, e]))
              simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, cp, Bool.not_true,
                Bool.false_eq_true, or_false] at pr
              obtain ⟨k1, k2⟩ := iK b hb hP'
              rw [hzb] at pr
              rw [Nat.testBit_and, Nat.testBit_and, k1, k2, pr.1.1.1.2, pr.1.1.2]
              exact ⟨rfl, rfl⟩
          · refine dfs_sound cx hsubs fuel (v+1) rest' P _ _ _ t1 toks' h hrest' ⟨iP, ?_, ?_⟩
            · intro b hb hP
              have hne : conv b ≠ y.b := fun e => hy ⟨b, hb, e⟩
              obtain ⟨w, z, vw, hCw, hz, hzb⟩ := above b hb hP hne
              refine ⟨w, z, by omega, ?_, hz, hzb⟩
              rw [testBit_xor_one, hCw]; simp; omega
            · intro b hb hP
              have hne : conv b ≠ y.b := fun e => hy ⟨b, hb, e⟩
              obtain ⟨w, z, vw, hCw, hz, hzb⟩ := above b hb hP hne
              have pr := cx.table v w y z vw hvy hz
              simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                Nat.beq_eq, Bool.eq_false_iff, ne_eq] at pr
              obtain ⟨k1, k2⟩ := iK b hb hP
              have C2w : (C ^^^ (1 <<< v)).testBit w = true := by
                rw [testBit_xor_one, hCw]; simp; omega
              constructor
              · by_cases e : keyL (conv b) = keyL y.b
                · rw [e]
                  apply clearIf_keep _ _ _ _ (e ▸ k1)
                  intro z0
                  have lm : y.lm.testBit w = true := by
                    rcases pr.1.2 with q|q
                    · exact absurd (hzb ▸ e) q
                    · exact q
                  have := congrArg (fun t => t.testBit w) z0
                  simp only [Nat.testBit_and, C2w, lm, Nat.zero_testBit] at this
                  exact absurd this (by simp)
                · rw [testBit_clearIf _ _ _ _ _ e]; exact k1
              · by_cases e : keyR (conv b) = keyR y.b
                · rw [e]
                  apply clearIf_keep _ _ _ _ (e ▸ k2)
                  intro z0
                  have rm : y.rm.testBit w = true := by
                    rcases pr.2 with q|q
                    · exact absurd (hzb ▸ e) q
                    · exact q
                  have := congrArg (fun t => t.testBit w) z0
                  simp only [Nat.testBit_and, C2w, rm, Nat.zero_testBit] at this
                  exact absurd this (by simp)
                · rw [testBit_clearIf _ _ _ _ _ e]; exact k2
    rw [if_neg h0] at h
    by_cases h12 : (tok == 1 || tok == 2) = true
    · rw [if_pos h12] at h
      -- a counting leaf
      split at h
      · split at h
        · rename_i ks rest2 hrl
          have len := readList_length _ _ _ _ hrl
          have card := cx.search.count
          by_cases t1 : (tok == 1) = true
          · rw [if_pos t1] at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              have := count_bound cx.keyL_inj (fun b hb hP => (iK b hb hP).1) hc.2
              omega
            · simp at h
          · rw [if_neg t1] at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              have := count_bound cx.keyR_inj (fun b hb hP => (iK b hb hP).2) hc.2
              omega
            · simp at h
        · simp at h
      · simp at h
    rw [if_neg h12] at h
    by_cases h7 : (tok == 7) = true
    · rw [if_pos h7] at h
      split at h
      · rename_i q ts
        split at h
        · rename_i ls r ts' hls
          split at h
          · rename_i rs tail hrs
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have bound := cover_bound cx.keyL_inj cx.keyR_inj (ls := ls) (rs := rs) (fun b hb hP => by
                obtain ⟨w, y, kw, hw, hy, ey⟩ := iC b hb hP
                have hy' : rest[w-k]? = some y := by
                  rw [hr, List.getElem?_drop, show k+(w-k) = w by omega]
                  exact hy
                have hout := coverOK_spec rest k (w-k) y hc.2 hy'
                  (by rwa [show k+(w-k) = w by omega])
                rw [ey, testBit_maskOf, testBit_maskOf] at hout
                exact hout)
              have ll := readList_length _ _ _ _ hls
              have lr := readList_length _ _ _ _ hrs
              have card := cx.search.count
              omega
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    rw [if_neg h7] at h
    by_cases h3 : (tok == 3) = true
    · rw [if_pos h3] at h
      -- a Farkas leaf
      split at h
      · split at h
        · split at h
          · rename_i hg; exact farkas_sound cx.model iP hg
          · simp at h
        · simp at h
      · simp at h
    rw [if_neg h3] at h
    by_cases h6 : (tok == 6) = true
    · rw [if_pos h6] at h
      -- no candidates left
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨c0, lt⟩ := hc
        have card := cx.search.count
        have := count_bound (K := 0) (ks := []) cx.keyL_inj (fun b hb hP => by
          obtain ⟨w, _, _, hw, _, _⟩ := iC b hb hP
          rw [c0, Nat.zero_testBit] at hw
          exact absurd hw (by simp)) (by simp)
        simp at this
        omega
      · simp at h
    rw [if_neg h6] at h
    by_cases h4 : (tok == 4) = true
    · rw [if_pos h4] at h
      -- an equal-step leaf
      split at h
      · split at h
        · split at h
          · rename_i hg; exact gap_sound cx.model iP hg
          · simp at h
        · simp at h
      · simp at h
    rw [if_neg h4] at h
    simp at h

theorem pieces_closed (cx : Ctx p vs x S) {subs : List St}
    (hp : ∀ j < subs.length, ∃ d, pieceOK p vs subs j d = true) :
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
    refine dfs_sound cx (subs := subs.take j) ?_ _ _ _ _ _ _ _ _ _ ht rfl inv
    intro i st' hi
    rw [List.getElem?_take] at hi
    split_ifs at hi with lt
    exact ih i lt st' hi

end Walk

/-- One profile's certificate rules out every packet with that profile. -/
theorem profile_sound {p : Prof} {keys : List (ℕ × ℕ)} {vs : List Vtx} {subs : List St}
    {dr : List ℕ} (small : p.n ≤ 64) (hv : vtxsOK p keys vs = true)
    (hp : ∀ j < subs.length, ∃ d, pieceOK p vs subs j d = true) (hr : rootOK p vs subs dr = true)
    {x : ℕ → ℤ} {S : Finset PacketSixteen.Block}
    (model : PacketSixteen.Model x p.n p.L p.H p.s S)
    (search : PacketSixteen.Search p.n p.L p.H p.s p.T S) : False := by
  simp only [vtxsOK, Bool.and_eq_true] at hv
  obtain ⟨⟨hk, hb⟩, ht⟩ := hv
  have hmap := blocksEq_map _ _ hb
  have cx : Ctx p vs x S := ⟨model, search, small, fun v w y z vw hy hz => by
    simpa using tableOK_spec vs 0 ht v w y z vw hy hz⟩
  unfold rootOK at hr
  simp only [Option.isSome_iff_exists] at hr
  obtain ⟨t, ht'⟩ := hr
  refine dfs_sound cx (pieces_closed cx hp) _ _ _ _ _ _ _ _ _ ht' (by simp) ⟨by simp, ?_, ?_⟩
  · intro b hbS _
    have hm : conv b ∈ vs.map (·.b) := by rw [hmap]; exact mem_blocksOf hk (search.shape b hbS)
    obtain ⟨y, hy, hyb⟩ := List.mem_map.mp hm
    obtain ⟨w, hw⟩ := List.mem_iff_getElem?.mp hy
    have wl : w < vs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hw
      exact absurd hw (by simp)
    refine ⟨w, y, Nat.zero_le _, ?_, hw, hyb⟩
    rw [Nat.testBit_two_pow_sub_one]; simpa using wl
  · intro b hbS _
    have hm : conv b ∈ vs.map (·.b) := by rw [hmap]; exact mem_blocksOf hk (search.shape b hbS)
    obtain ⟨y, hy, hyb⟩ := List.mem_map.mp hm
    constructor
    · rw [testBit_maskOf]; exact List.mem_map.mpr ⟨y, hy, by rw [hyb]⟩
    · rw [testBit_maskOf]; exact List.mem_map.mpr ⟨y, hy, by rw [hyb]⟩

/-- The restricted root cannot omit a legal block: Lean checks the exact suffix
    against the target profile's complete key set. Pair checks stay at the original indices. -/
theorem profile_suffix_sound {p : Prof} {keys : List (ℕ × ℕ)} {vs : List Vtx} {subs : List St}
    {k : ℕ} {dr : List ℕ} (small : p.n ≤ 64)
    (hk : keysComplete p keys = true) (hb : blocksEq (vs.drop k) (blocksOf p keys) = true)
    (ht : tableOK 0 vs = true)
    (hp : ∀ j < subs.length, ∃ d, pieceOK p vs subs j d = true)
    (hr : rootSuffixOK p k vs subs dr = true)
    {x : ℕ → ℤ} {S : Finset PacketSixteen.Block}
    (model : PacketSixteen.Model x p.n p.L p.H p.s S)
    (search : PacketSixteen.Search p.n p.L p.H p.s p.T S) : False := by
  have hmap := blocksEq_map _ _ hb
  have cx : Ctx p vs x S := ⟨model, search, small, fun v w y z vw hy hz => by
    simpa using tableOK_spec vs 0 ht v w y z vw hy hz⟩
  unfold rootSuffixOK at hr
  simp only [Option.isSome_iff_exists] at hr
  obtain ⟨t, ht'⟩ := hr
  refine dfs_sound cx (pieces_closed cx hp) _ _ _ _ _ _ _ _ _ ht' rfl ⟨by simp, ?_, ?_⟩
  · intro b hbS _
    have hm : conv b ∈ (vs.drop k).map (·.b) := by
      rw [hmap]
      exact mem_blocksOf hk (search.shape b hbS)
    obtain ⟨y, hy, hyb⟩ := List.mem_map.mp hm
    obtain ⟨w, hw⟩ := List.mem_iff_getElem?.mp hy
    have wl : w < (vs.drop k).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hw
      exact absurd hw (by simp)
    refine ⟨k+w, y, by omega, ?_, ?_, hyb⟩
    · rw [testBit_maskOf, List.mem_range'_1]
      omega
    · simpa [List.getElem?_drop] using hw
  · intro b hbS _
    have hm : conv b ∈ (vs.drop k).map (·.b) := by
      rw [hmap]
      exact mem_blocksOf hk (search.shape b hbS)
    obtain ⟨y, hy, hyb⟩ := List.mem_map.mp hm
    constructor
    · rw [testBit_maskOf]; exact List.mem_map.mpr ⟨y, hy, by rw [hyb]⟩
    · rw [testBit_maskOf]; exact List.mem_map.mpr ⟨y, hy, by rw [hyb]⟩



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
#print axioms KernelTree.cover_bound
#print axioms KernelTree.coverOK_spec
#print axioms KernelTree.dfs_sound
#print axioms KernelTree.profile_sound
#print axioms KernelTree.profile_suffix_sound
#print axioms KernelTree.search_le_left
#print axioms KernelTree.search_le_right
