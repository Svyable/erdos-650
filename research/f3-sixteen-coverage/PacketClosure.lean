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

/-- Each contradiction can be checked using ranks alone. -/
inductive Clash (n : ℕ) (S : Family) : Prop where
  | nested {i j a b} : Equal S i j a b → a ≤ i → j ≤ b → (a < i ∨ j < b) →
      i < j → b < n → Clash n S
  | left {i j a b} : Equal S i j a b → First S i j → First S a b →
      (i,j) ≠ (a,b) → Clash n S
  | right {i j a b} : Equal S i j a b → Last S i j → Last S a b →
      (i,j) ≠ (a,b) → Clash n S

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

theorem Model.noClash (h : Model x n L H strict S) : ¬ Clash n S := by
  intro c
  cases c with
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

end PacketSixteen
#print axioms PacketSixteen.Equal.sound
#print axioms PacketSixteen.Model.noClash
#print axioms PacketSixteen.Ranked.escape
#print axioms PacketSixteen.rectangle
