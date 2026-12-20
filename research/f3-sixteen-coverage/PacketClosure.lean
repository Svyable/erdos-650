import PacketRules

/-! A finite obstruction for ordered cut packets. Only the two endpoint
triples of each block are used. No metric data enter the search. -/
set_option autoImplicit false
namespace PacketSixteen
open WindowBudget Finset

/-- A difference identity between two intervals. In particular, the
halving rule needs a common *total*, not a common midpoint. -/
inductive Equal (S : Family) : ℕ → ℕ → ℕ → ℕ → Prop where
  | refl (i j) : Equal S i j i j
  | ap {i t j} : Triple S i t j → Equal S i t t j
  | paired {b : Block} : b ∈ S → Equal S b.i b.u b.v b.j
  | fourth {b : Block} : b ∈ S → b.t < b.s → Equal S b.i b.u b.t b.s
  | symm {i j a b} : Equal S i j a b → Equal S a b i j
  | trans {i j a b c d} : Equal S i j a b → Equal S a b c d → Equal S i j c d
  | swap {i j a b} : Equal S i j a b → Equal S i a j b
  | add {i t j a b c} : Equal S i t a b → Equal S t j b c → Equal S i j a c
  | cross {i t j a b c} : Equal S i t b c → Equal S t j a b → Equal S i j a c
  | half {i t j a b c} :
      Equal S i t t j → Equal S a b b c → Equal S i j a c → Equal S i t a b

/-- Strict comparisons between gaps, including the two-cut width constraint.
Signed endpoints keep the swap rule valid even for overlapping intervals. -/
inductive Shorter (n : ℕ) (S : Family) : ℕ → ℕ → ℕ → ℕ → Prop where
  | width {b d : Block} : b ∈ S → d ∈ S → Shorter n S b.i b.u d.i d.j
  | nested {i j a b : ℕ} : a ≤ i → j ≤ b → (a < i ∨ j < b) → i < n → b < n →
      Shorter n S i j a b
  | move {i j a b c d e f : ℕ} :
      Equal S i j c d → Shorter n S i j a b → Equal S a b e f → Shorter n S c d e f
  | swap {i j a b : ℕ} : Shorter n S i j a b → Shorter n S i a j b
  | chain {i j a b c d : ℕ} :
      Shorter n S i j a b → Shorter n S a b c d → Shorter n S i j c d
  | add {i j k a b c : ℕ} :
      Shorter n S i j a b → Shorter n S j k b c → Shorter n S i k a c
  | half {i j k a b c : ℕ} :
      Equal S i j j k → Equal S a b b c → Shorter n S i k a c → Shorter n S i j a b

/-- The four gaps in a row have one common step. -/
def RowEquations (x : ℕ → ℤ) (b : Block) : Prop :=
  ∃ a : ℤ, x b.u - x b.i = a ∧ x b.t - x b.u = a ∧
    x b.v - x b.s = a ∧ x b.j - x b.v = a

inductive Clash (n : ℕ) (S : Family) : Prop where
  | linear :
      (∀ x : ℕ → ℤ,
        (∀ i j, i < j → j < n → x i < x j) →
        (∀ b ∈ S, RowEquations x b) → False) → Clash n S
  | cycle {i j : ℕ} : Shorter n S i j i j → Clash n S
  | nested {i j a b} : Equal S i j a b → a ≤ i → j ≤ b → (a < i ∨ j < b) →
      i < j → b < n → Clash n S
  | left {i j a b} : Equal S i j a b → First S i j → First S a b →
      (i,j) ≠ (a,b) → Clash n S
  | right {i j a b} : Equal S i j a b → Last S i j → Last S a b →
      (i,j) ≠ (a,b) → Clash n S
  /-- The row equations alone force two distinct selected rows to share a step. -/
  | steps {b d : Block} : b ∈ S → d ∈ S → b ≠ d →
      (∀ x : ℕ → ℤ, (∀ c ∈ S, RowEquations x c) → x b.u - x b.i = x d.u - x d.i) →
      Clash n S

variable {x : ℕ → ℤ} {n L H : ℕ} {strict : Bool} {S : Family} {k : ℤ} {D A : Marks}

theorem Equal.sound {i j a b : ℕ} (e : Equal S i j a b) (h : Model x n L H strict S) :
    x j - x i = x b - x a := by
  induction e with
  | paired hb =>
    obtain ⟨_,q⟩ := h.blocks _ hb
    rw [q.ap.1,q.ap.2.2.2]
  | fourth hb lt =>
    obtain ⟨_,q⟩ := h.blocks _ hb
    rw [q.ap.1,q.link lt]
  | ap t => have := h.ap (.inl t); omega
  | _ => omega

theorem Shorter.sound {i j a b : ℕ} (e : Shorter n S i j a b)
    (h : Model x n L H strict S) : x j - x i < x b - x a := by
  induction e with
  | @width b d hb hd =>
    obtain ⟨g,r⟩ := h.blocks b hb
    obtain ⟨_,q⟩ := h.blocks d hd
    obtain ⟨di,_,_,_,dj,dn,_,_⟩ := q.shape
    have := h.frame.le (show d.i ≤ L-1 by omega) (show L-1 < n by
      obtain ⟨_,_,_⟩ := h.frame.sizes
      omega)
    have := h.frame.le dj dn
    have := r.step.2.1
    have := r.ap.1
    obtain ⟨_,_,_,_⟩ := h.frame.cuts
    omega
  | @nested i j a b u v w hi hb =>
    have := h.frame.le u hi
    have := h.frame.le v hb
    rcases w with l|r
    · have := h.frame.increasing a i l hi
      omega
    · have := h.frame.increasing j b r hb
      omega
  | move l _ r ih =>
    rw [← l.sound h,← r.sound h]
    exact ih
  | half l r _ ih =>
    have := l.sound h
    have := r.sound h
    omega
  | _ => omega

theorem Model.noClash (h : Model x n L H strict S) : ¬ Clash n S := by
  intro c
  cases c with
  | linear cert =>
    exact cert x h.frame.increasing (fun b hb => by
      obtain ⟨a, qa⟩ := h.blocks b hb
      exact ⟨a, qa.ap⟩)
  | cycle e => exact (lt_irrefl _ (e.sound h))
  | @nested i j a b e u v w lt hi =>
    have := e.sound h
    have := h.frame.le u (by omega)
    have := h.frame.le v hi
    rcases w with l|r
    · have := h.frame.increasing a i l (by omega)
      omega
    · have := h.frame.increasing j b r hi
      omega
  | left e f g ne =>
    obtain ⟨rfl,rfl⟩ := h.first_gap f g (e.sound h)
    exact ne rfl
  | right e f g ne =>
    obtain ⟨rfl,rfl⟩ := h.last_gap f g (e.sound h)
    exact ne rfl
  | steps hb hd ne forced =>
    exact ne (h.unique _ hb _ hd (forced x fun c hc => by
      obtain ⟨a, qa⟩ := h.blocks c hc
      exact ⟨a, qa.ap⟩))

/-- This weaker specification drops translated missing cells, degree bounds,
and all comparisons with additional middle or outer progressions. -/
structure Search (n L H : ℕ) (strict : Bool) (T : ℕ) (S : Family) : Prop where
  count : S.card = T
  uniqueL : ∀ b ∈ S, ∀ d ∈ S, b.i=d.i → b.u=d.u → b=d
  uniqueR : ∀ b ∈ S, ∀ d ∈ S, b.v=d.v → b.j=d.j → b=d
  shape : ∀ b ∈ S, Shape n L H strict b
  order : ∀ i t j a b c, Triple S i t j → Triple S a b c → Ordered i t j a b c

theorem Ranked.escape (h : Ranked k D A x n L H strict) :
    ∃ S : Family, Search n L H strict D.card S ∧ ¬ Clash n S := by
  obtain ⟨S,card,m⟩ := h.model
  exact ⟨S,⟨card,m.candidate.uniqueL,m.candidate.uniqueR,m.candidate.shape,fun _ _ _ _ _ _ a b =>
    (m.candidate.order _ _ _ (.inl a) _ _ _ (.inl b)).1⟩,m.noClash⟩

/-- The two old forced-gap exceptions have this same four-triple witness. -/
theorem rectangle {i a t u v j b : ℕ}
    (p : Triple S i t j) (q : Triple S i u b)
    (r : Triple S a u j) (s : Triple S a v b)
    (f : First S i t) (g : First S a v) (ne : (i,t) ≠ (a,v)) : Clash n S := by
  have long : Equal S i j a b := (.cross (.ap q) (Equal.ap r).symm)
  exact .left (.half (.ap p) (.ap s) long) f g ne


/-- The two triples with common midpoint force precisely the crossed gap.
The left step cannot contain an entire two-cut span. -/
theorem width_rectangle {i t j a b : ℕ} {d : Block}
    (p : Triple S i t j) (q : Triple S a t b) (f : First S i b)
    (hd : d ∈ S) (l : a ≤ d.i) (r : d.j ≤ j) (hi : d.i < n) (hj : j < n) :
    Clash n S := by
  have eq : Equal S i b a j := .cross (.ap p) (Equal.ap q).symm
  obtain ⟨c,hc,ci,cu⟩ := f
  have w : Shorter n S i b d.i d.j := by
    rw [← ci,← cu]
    exact .width hc hd
  have e : Shorter n S a j d.i d.j := .move eq w (.refl _ _)
  by_cases el : a = d.i
  · by_cases er : d.j = j
    · rw [el,←er] at e
      exact .cycle e
    exact .cycle (.chain e (.nested l r (.inr (lt_of_le_of_ne r er)) hi hj))
  exact .cycle (.chain e (.nested l r (.inl (lt_of_le_of_ne l el)) hi hj))

/-- Four members of the width-free 15-mark control already contradict the cuts. -/
theorem control_core
    (p : Block.mk 2 5 10 2 5 10 ∈ S)
    (q : Block.mk 3 5 8 5 8 10 ∈ S)
    (f : Block.mk 2 8 12 2 8 12 ∈ S)
    (d : Block.mk 4 7 10 4 7 10 ∈ S) : Clash 15 S := by
  exact width_rectangle (i:=2) (t:=5) (j:=10) (a:=3) (b:=8)
    ⟨_,p,.inl ⟨rfl,rfl,rfl⟩⟩ ⟨_,q,.inl ⟨rfl,rfl,rfl⟩⟩ ⟨_,f,rfl,rfl⟩
    d (by decide) (by decide) (by decide) (by decide)

end PacketSixteen
#print axioms PacketSixteen.width_rectangle
#print axioms PacketSixteen.control_core
#print axioms PacketSixteen.Equal.sound
#print axioms PacketSixteen.Shorter.sound
#print axioms PacketSixteen.Model.noClash
#print axioms PacketSixteen.Ranked.escape
#print axioms PacketSixteen.rectangle
