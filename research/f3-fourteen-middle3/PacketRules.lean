import PacketRanks

/-! Necessary combinatorial conditions. No coordinates enter Candidate. -/
set_option autoImplicit false
namespace PacketRanks
open WindowBudget Finset

abbrev Family := Finset Block
def First (S : Family) (i u : ℕ) := ∃ b ∈ S, b.i=i ∧ b.u=u
def Last (S : Family) (v j : ℕ) := ∃ b ∈ S, b.v=v ∧ b.j=j
def Triple (S : Family) (i t j : ℕ) :=
  ∃ b ∈ S, (b.i=i ∧ b.u=t ∧ b.t=j) ∨ (b.s=i ∧ b.v=t ∧ b.j=j)

/-- Both endpoint triples plus the central progression of a long menu.
The two additional translates are tested separately. -/
def Extended (S : Family) (i t j : ℕ) :=
  Triple S i t j ∨ ∃ b ∈ S, Long b ∧ b.u=i ∧ b.t=t ∧ b.v=j

def Translates (n : ℕ) (S : Family) (b : Block) (w z : ℕ) :=
  w < b.i ∧ b.j < z ∧ z < n ∧
  ¬(First S w b.u ∧ First S b.i b.t) ∧
  ¬(First S w b.t ∧ First S b.i b.v) ∧
  ¬(Last S b.u b.j ∧ Last S b.t z) ∧
  ¬(Last S b.t b.j ∧ Last S b.v z)

/-- The two progressions through the outer ranks must also respect
every recorded progression, including those with middle-only endpoints. -/
def Ordered (i t j i' t' j' : ℕ) :=
  (i ≤ i' → j ≤ j' → t ≤ t') ∧
  (i ≤ i' → j ≤ j' → t = t' → i = i' ∧ j = j')

def Fits (S : Family) (i t j : ℕ) :=
  ∀ a b c, Extended S a b c →
    Ordered i t j a b c ∧ Ordered a b c i t j

structure Candidate (n L H : ℕ) (strict : Bool) (S : Family) : Prop where
  shape : ∀ b ∈ S, Shape n L H strict b
  uniqueL : ∀ b ∈ S, ∀ d ∈ S, b.i=d.i → b.u=d.u → b=d
  uniqueR : ∀ b ∈ S, ∀ d ∈ S, b.v=d.v → b.j=d.j → b=d
  order : ∀ i t j, Extended S i t j → Fits S i t j
  long : ∀ b ∈ S, Long b → ∃ w z, Translates n S b w z ∧ Fits S w b.i b.u ∧ Fits S b.v b.j z

structure Model (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) (S : Family) : Prop where
  frame : Frame x n L H strict
  blocks : ∀ b ∈ S, ∃ a, Realizes x n L H strict a b
  unique : ∀ b ∈ S, ∀ d ∈ S, x b.u-x b.i=x d.u-x d.i → b=d

variable {x : ℕ → ℤ} {n L H : ℕ} {strict : Bool} {S : Family} {k : ℤ} {D A : Marks}

theorem Ranked.withOrigins (h : Ranked k D A x n L H strict) :
    ∃ S : Family, S.card = D.card ∧ Model x n L H strict S ∧
      ∀ b ∈ S, ∃ a ∈ D, Realizes x n L H strict a b ∧ a ∣ x b.i + k := by
  classical
  choose f hf using fun a : {a // a ∈ D} => h.anchored a.property
  have inj : Function.Injective f := by
    intro a b t
    have q := (hf a).1.ap.1
    rw [t,(hf b).1.ap.1] at q
    exact Subtype.ext q.symm
  refine ⟨D.attach.image f,by rw [card_image_of_injective _ inj,card_attach],⟨h.frame,?_,?_⟩,?_⟩
  · intro b hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact ⟨_,(hf a).1⟩
  · intro b hb d hd t
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hd
    rw [(hf a).1.ap.1,(hf c).1.ap.1] at t
    exact congrArg f (Subtype.ext t)

  · intro b hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact ⟨a.val,a.property,hf a⟩

theorem Ranked.model (h : Ranked k D A x n L H strict) :
    ∃ S : Family, S.card = D.card ∧ Model x n L H strict S := by
  obtain ⟨S,c,m,_⟩ := h.withOrigins
  exact ⟨S,c,m⟩

lemma Model.ap (h : Model x n L H strict S) {i t j : ℕ} (p : Extended S i t j) :
    i < t ∧ t < j ∧ j < n ∧ x i+x j = 2*x t := by
  rcases p with ⟨b,hb,trip⟩|⟨b,hb,g,rfl,rfl,rfl⟩
  · obtain ⟨a,q⟩ := h.blocks b hb
    obtain ⟨_,_,_,_,_,_,_,e⟩ := q.shape
    obtain ⟨_,_,_,_⟩ := q.ap
    rcases trip with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rcases e with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_,_,_⟩ <;> omega
  · obtain ⟨a,q⟩ := h.blocks b hb
    obtain ⟨_,_,_,_,_,_,_,_⟩ := q.shape
    obtain ⟨_,_,e3,_⟩ := q.ap
    unfold Long at g
    rw [← g.2.1] at e3
    omega

lemma Model.first_gap (h : Model x n L H strict S) {i u s t : ℕ}
    (a : First S i u) (b : First S s t) (eq : x u - x i = x t - x s) : i=s ∧ u=t := by
  obtain ⟨c,hc,rfl,rfl⟩ := a
  obtain ⟨d,hd,rfl,rfl⟩ := b
  rw [h.unique _ hc _ hd eq]
  exact ⟨rfl,rfl⟩

lemma Model.last_gap (h : Model x n L H strict S) {i u s t : ℕ}
    (a : Last S i u) (b : Last S s t) (eq : x u - x i = x t - x s) : i=s ∧ u=t := by
  obtain ⟨c,hc,rfl,rfl⟩ := a
  obtain ⟨d,hd,rfl,rfl⟩ := b
  obtain ⟨_,q⟩ := h.blocks c hc
  obtain ⟨_,r⟩ := h.blocks d hd
  rw [h.unique _ hc _ hd (by rw [q.ap.1,r.ap.1,←q.ap.2.2.2,←r.ap.2.2.2]; exact eq)]
  exact ⟨rfl,rfl⟩

lemma Frame.order (h : Frame x n L H strict) {i t j a b c : ℕ}
    (r : i<t ∧ t<j ∧ j<n ∧ x i+x j=2*x t)
    (s : a<b ∧ b<c ∧ c<n ∧ x a+x c=2*x b) : Ordered i t j a b c := by
  have m (u : i ≤ a) (v : j ≤ c) : x i ≤ x a ∧ x j ≤ x c :=
    ⟨h.le u (by omega),h.le v (by omega)⟩
  constructor
  · intro u v
    have := m u v
    by_contra! ne
    have := h.increasing _ _ ne (by omega)
    omega
  · intro u v e
    have := m u v
    subst b
    exact ⟨h.inject (by omega) (by omega) (by omega),h.inject (by omega) (by omega) (by omega)⟩

lemma Model.fits (h : Model x n L H strict S) {i t j : ℕ}
    (r : i<t ∧ t<j ∧ j<n ∧ x i+x j=2*x t) : Fits S i t j :=
  fun _ _ _ e => ⟨h.frame.order r (h.ap e),h.frame.order (h.ap e) r⟩

theorem Model.candidate (h : Model x n L H strict S) : Candidate n L H strict S := by
  refine ⟨fun b hb => (h.blocks b hb).choose_spec.shape,?_,?_,fun _ _ _ p => h.fits (h.ap p),?_⟩
  · intro b hb d hd e f
    exact h.unique b hb d hd (by rw [e,f])
  · intro b hb d hd e f
    obtain ⟨_,q⟩ := h.blocks b hb
    obtain ⟨_,r⟩ := h.blocks d hd
    exact h.unique b hb d hd (by rw [q.ap.1,r.ap.1,←q.ap.2.2.2,←r.ap.2.2.2,e,f])
  intro b hb long
  obtain ⟨a,q⟩ := h.blocks b hb
  obtain ⟨w,z,wi,jz,zr,wx,zx⟩ := q.extra long
  obtain ⟨_,_,_,_,_,_,_,_⟩ := q.shape
  obtain ⟨e1,e2,e3,e4⟩ := q.ap
  rw [← long.2.1] at e3
  refine ⟨w,z,⟨wi,jz,zr,?_,?_,?_,?_⟩,h.fits (by omega),h.fits (by omega)⟩
  · rintro ⟨u,v⟩
    have := h.first_gap u v (by omega)
    omega
  · rintro ⟨u,v⟩
    have := h.first_gap u v (by omega)
    omega
  · rintro ⟨u,v⟩
    have := h.last_gap u v (by omega)
    omega
  · rintro ⟨u,v⟩
    have := h.last_gap u v (by omega)
    omega

end PacketRanks
#print axioms PacketRanks.Ranked.model
#print axioms PacketRanks.Model.candidate
