/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import RowCertificates
import RankShadows

/-! Shadow templates: one row certificate, reused through order embeddings.

A template is a small family on `ranks` abstract marks together with a row
certificate (`RowCert`) for it. The certificate supplies row references,
multipliers and a verdict; Lean rebuilds every equation from the rows.

* `RowCert.refutes_shadow`: a checked certificate refutes every shadow of its
  rows. No frame, cut rank or step bound is used.
* `Model.reject_hit`: if an increasing embedding sends every template row to a
  row of an actual packet, that packet has no model.
* `Model.reject_mirrorHit`: the same for a decreasing embedding, through
  `Model.mirrorShadow`. The certificate is never read backward.

Hits are decidable, so a dispatcher can discharge a leaf with one Boolean
check: the template id and the image of each template rank.
-/
set_option autoImplicit false

namespace PacketSixteen

/-- A checked row certificate refutes every shadow of its rows. -/
theorem RowCert.refutes_shadow {m : ℕ} {S : Family} (c : RowCert)
    (h : c.check m S = true) (y : ℕ → ℤ) (hy : ShadowRealizes y m S) : False := by
  rcases c.meaning h with ⟨b, d, hb, hd, ne, forced⟩ | none
  · exact ne (hy.2.2 b hb d hd (forced y hy.2.1))
  · exact none y hy.1 hy.2.1

/-- Every mark of the row is one of the first `m` ranks. -/
def Block.inside (m : ℕ) (b : Block) : Prop :=
  b.i < m ∧ b.u < m ∧ b.t < m ∧ b.s < m ∧ b.v < m ∧ b.j < m

instance (m : ℕ) (b : Block) : Decidable (b.inside m) :=
  inferInstanceAs (Decidable (b.i < m ∧ b.u < m ∧ b.t < m ∧ b.s < m ∧ b.v < m ∧ b.j < m))

/-- A small refuted family on abstract ranks. -/
structure Template where
  ranks : ℕ
  rows : Family
  cert : RowCert

/-- Rows stay inside the ranks, and the certificate checks on these rows. -/
def Template.ok (τ : Template) : Prop :=
  (∀ b ∈ τ.rows, b.inside τ.ranks) ∧ τ.cert.check τ.ranks τ.rows = true

instance (τ : Template) : Decidable τ.ok :=
  inferInstanceAs (Decidable ((∀ b ∈ τ.rows, b.inside τ.ranks) ∧
    τ.cert.check τ.ranks τ.rows = true))

/-- Rank `k` of the template goes to mark `e[k]` of the packet. -/
def embed (e : List ℕ) (k : ℕ) : ℕ := e.getD k 0

/-- Increasing embedding into marks below `n`, sending every row into `T`. -/
def Template.hits (τ : Template) (n : ℕ) (T : Family) (e : List ℕ) : Prop :=
  (∀ j, j < τ.ranks → ∀ i, i < j → embed e i < embed e j) ∧
  (∀ j, j < τ.ranks → embed e j < n) ∧
  ∀ b ∈ τ.rows, b.reindex (embed e) ∈ T

instance (τ : Template) (n : ℕ) (T : Family) (e : List ℕ) : Decidable (τ.hits n T e) :=
  inferInstanceAs (Decidable ((∀ j, j < τ.ranks → ∀ i, i < j → embed e i < embed e j) ∧
    (∀ j, j < τ.ranks → embed e j < n) ∧ ∀ b ∈ τ.rows, b.reindex (embed e) ∈ T))

/-- Decreasing embedding: each row is sent to its reflection in `T`. -/
def Template.mirrorHits (τ : Template) (n : ℕ) (T : Family) (e : List ℕ) : Prop :=
  (∀ j, j < τ.ranks → ∀ i, i < j → embed e j < embed e i) ∧
  (∀ j, j < τ.ranks → embed e j < n) ∧
  ∀ b ∈ τ.rows, b.reflect (embed e) ∈ T

instance (τ : Template) (n : ℕ) (T : Family) (e : List ℕ) :
    Decidable (τ.mirrorHits n T e) :=
  inferInstanceAs (Decidable ((∀ j, j < τ.ranks → ∀ i, i < j → embed e j < embed e i) ∧
    (∀ j, j < τ.ranks → embed e j < n) ∧ ∀ b ∈ τ.rows, b.reflect (embed e) ∈ T))

private theorem block_eq_of_images {m : ℕ} {f : ℕ → ℕ}
    (inj : ∀ a c, a < m → c < m → f a = f c → a = c) {b d : Block}
    (hb : b.inside m) (hd : d.inside m)
    (e : f b.i = f d.i ∧ f b.u = f d.u ∧ f b.t = f d.t ∧ f b.s = f d.s ∧
      f b.v = f d.v ∧ f b.j = f d.j) : b = d := by
  unfold Block.inside at hb hd
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := hb
  obtain ⟨hd₁, hd₂, hd₃, hd₄, hd₅, hd₆⟩ := hd
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
  have h₁ := inj _ _ hb₁ hd₁ e₁
  have h₂ := inj _ _ hb₂ hd₂ e₂
  have h₃ := inj _ _ hb₃ hd₃ e₃
  have h₄ := inj _ _ hb₄ hd₄ e₄
  have h₅ := inj _ _ hb₅ hd₅ e₅
  have h₆ := inj _ _ hb₆ hd₆ e₆
  cases b
  cases d
  simp only [Block.mk.injEq]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

private theorem inj_of_order {m : ℕ} {f : ℕ → ℕ}
    (order : ∀ i j, i < j → j < m → f i ≠ f j) :
    ∀ a c, a < m → c < m → f a = f c → a = c := by
  intro a c ha hc eq
  rcases Nat.lt_trichotomy a c with lt | same | gt
  · exact absurd eq (order a c lt hc)
  · exact same
  · exact absurd eq.symm (order c a gt ha)

/-- One template refutation rules out every packet it embeds into. -/
theorem Model.reject_hit {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {T : Family}
    (h : Model x n L H s T) {τ : Template} (ok : τ.ok) {e : List ℕ}
    (hit : τ.hits n T e) : False := by
  obtain ⟨inside, check⟩ := ok
  obtain ⟨order, within, rows⟩ := hit
  have up : ∀ i j, i < j → j < τ.ranks → embed e i < embed e j :=
    fun i j hij hj => order j hj i hij
  have inj := inj_of_order (m := τ.ranks) (f := embed e) fun i j hij hj => by have := up i j hij hj; omega
  refine τ.cert.refutes_shadow check _ (h.shadow (embed e) up within rows ?_)
  intro b hb d hd eq
  refine block_eq_of_images inj (inside b hb) (inside d hd) ?_
  simp only [Block.reindex, Block.mk.injEq] at eq
  exact eq

/-- The mirror family is refuted by the same certificate, read forward. -/
theorem Model.reject_mirrorHit {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {T : Family}
    (h : Model x n L H s T) {τ : Template} (ok : τ.ok) {e : List ℕ}
    (hit : τ.mirrorHits n T e) : False := by
  obtain ⟨inside, check⟩ := ok
  obtain ⟨order, within, rows⟩ := hit
  have down : ∀ i j, i < j → j < τ.ranks → embed e j < embed e i :=
    fun i j hij hj => order j hj i hij
  have inj := inj_of_order (m := τ.ranks) (f := embed e) fun i j hij hj => by have := down i j hij hj; omega
  refine τ.cert.refutes_shadow check _ (h.mirrorShadow (embed e) down within rows ?_)
  intro b hb d hd eq
  refine block_eq_of_images inj (inside b hb) (inside d hd) ?_
  simp only [Block.reflect, Block.mk.injEq] at eq
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := eq
  exact ⟨e₆, e₅, e₄, e₃, e₂, e₁⟩

/-! ### The six-rank equal-step template

Rows `A = (0,2,4)` and `M = (1,2,3;2,3,4)` give `x 2 - x 0 = x 3 - x 1`,
the step of `E = (1,3,5)`. The identity touches five ranks; rank 5 is kept
only because `E` must be a whole row of the packet. -/

def t6A : Block := ⟨0,2,4,0,2,4⟩
def t6M : Block := ⟨1,2,3,2,3,4⟩
def t6E : Block := ⟨1,3,5,1,3,5⟩

def t6Cert : RowCert :=
  { rows := [(t6M, 1, 0, 1), (t6A, -1, 0, 0)],
    verdict := .steps t6E t6A 1, bound := 6 }

def t6 : Template := { ranks := 6, rows := {t6A, t6M, t6E}, cert := t6Cert }

theorem t6_ok : t6.ok := by decide +kernel

/-- An actual `P15_4_10_0` equal-step leaf packet (ten rows). -/
def leaf410 : Family :=
  {⟨3,4,7,7,9,11⟩, ⟨3,7,11,3,7,11⟩, ⟨3,8,12,3,8,12⟩, ⟨3,9,13,3,9,13⟩, ⟨3,6,10,3,6,10⟩,
    ⟨3,5,8,5,8,10⟩, ⟨2,7,12,2,7,12⟩, ⟨2,9,14,2,9,14⟩, ⟨1,8,13,1,8,13⟩, ⟨1,5,10,1,5,10⟩}

/-- An actual `P15_3_11_0` equal-step leaf packet (six rows). -/
def leaf3110 : Family :=
  {⟨2,10,13,2,10,13⟩, ⟨2,8,11,2,8,11⟩, ⟨2,7,10,7,10,12⟩, ⟨1,10,14,1,10,14⟩,
    ⟨1,9,13,1,9,13⟩, ⟨1,7,12,1,7,12⟩}

/-- Their reflections `k ↦ 14 - k`, packets of the mirror profiles. -/
def leaf410Mirror : Family :=
  {⟨3,5,7,7,10,11⟩, ⟨3,7,11,3,7,11⟩, ⟨2,6,11,2,6,11⟩, ⟨1,5,11,1,5,11⟩, ⟨4,8,11,4,8,11⟩,
    ⟨4,6,9,6,9,11⟩, ⟨2,7,12,2,7,12⟩, ⟨0,5,12,0,5,12⟩, ⟨1,6,13,1,6,13⟩, ⟨4,9,13,4,9,13⟩}

def leaf3110Mirror : Family :=
  {⟨1,4,12,1,4,12⟩, ⟨3,6,12,3,6,12⟩, ⟨2,4,7,4,7,12⟩, ⟨0,4,13,0,4,13⟩,
    ⟨1,5,13,1,5,13⟩, ⟨2,7,13,2,7,13⟩}

theorem leaf410_hit : t6.hits 15 leaf410 [1,3,5,8,10,12] := by decide +kernel
theorem leaf3110_hit : t6.hits 15 leaf3110 [1,2,7,10,12,13] := by decide +kernel
theorem leaf410Mirror_hit : t6.mirrorHits 15 leaf410Mirror [13,11,9,6,4,2] := by
  decide +kernel
theorem leaf3110Mirror_hit : t6.mirrorHits 15 leaf3110Mirror [13,12,7,4,2,1] := by
  decide +kernel

theorem leaf410_refuted {x : ℕ → ℤ} {L H : ℕ} {s : Bool}
    (h : Model x 15 L H s leaf410) : False := h.reject_hit t6_ok leaf410_hit

theorem leaf3110_refuted {x : ℕ → ℤ} {L H : ℕ} {s : Bool}
    (h : Model x 15 L H s leaf3110) : False := h.reject_hit t6_ok leaf3110_hit

theorem leaf410Mirror_refuted {x : ℕ → ℤ} {L H : ℕ} {s : Bool}
    (h : Model x 15 L H s leaf410Mirror) : False :=
  h.reject_mirrorHit t6_ok leaf410Mirror_hit

theorem leaf3110Mirror_refuted {x : ℕ → ℤ} {L H : ℕ} {s : Bool}
    (h : Model x 15 L H s leaf3110Mirror) : False :=
  h.reject_mirrorHit t6_ok leaf3110Mirror_hit

/-! ### Negative controls -/

/-- Missing row: drop the image of `E` and the embedding no longer hits. -/
theorem control_missingRow :
    ¬ t6.hits 15 (leaf410.erase ⟨3,8,12,3,8,12⟩) [1,3,5,8,10,12] := by decide +kernel

/-- Missing endpoint: with five ranks, `E` loses its endpoint and the template fails. -/
theorem control_missingEndpoint : ¬ ({ t6 with ranks := 5 } : Template).ok := by
  decide +kernel

/-- Endpoint past the packet: a rank sent to mark 15 is rejected. -/
theorem control_outsidePacket : ¬ t6.hits 15 leaf410 [1,3,5,8,10,15] := by decide +kernel

/-- Wrong sign: the same rows with the verdict negated do not check. -/
theorem control_wrongSign :
    ({ t6Cert with verdict := .steps t6E t6A (-1) } : RowCert).check 6 t6.rows = false := by
  decide +kernel

/-- No distinctness witness: without the row `E` the certificate does not pass. -/
theorem control_noWitness : t6Cert.check 6 {t6A, t6M} = false := by decide +kernel

/-- Equal steps of one row are no contradiction. -/
theorem control_sameRow :
    ({ t6Cert with verdict := .steps t6A t6A 1 } : RowCert).check 6 t6.rows = false := by
  decide +kernel

/-- Orientation matters: the forward embedding is not a mirror hit. -/
theorem control_orientation : ¬ t6.mirrorHits 15 leaf410 [1,3,5,8,10,12] := by
  decide +kernel

end PacketSixteen

#print axioms PacketSixteen.RowCert.refutes_shadow
#print axioms PacketSixteen.Model.reject_hit
#print axioms PacketSixteen.Model.reject_mirrorHit
#print axioms PacketSixteen.t6_ok
#print axioms PacketSixteen.leaf410_refuted
#print axioms PacketSixteen.leaf3110_refuted
#print axioms PacketSixteen.leaf410Mirror_refuted
#print axioms PacketSixteen.leaf3110Mirror_refuted
#print axioms PacketSixteen.control_missingRow
#print axioms PacketSixteen.control_missingEndpoint
#print axioms PacketSixteen.control_outsidePacket
#print axioms PacketSixteen.control_wrongSign
#print axioms PacketSixteen.control_noWitness
#print axioms PacketSixteen.control_sameRow
#print axioms PacketSixteen.control_orientation
