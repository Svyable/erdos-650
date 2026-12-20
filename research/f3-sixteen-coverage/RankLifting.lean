import PacketClosure

/-! Renumbering preserves local contradiction certificates. A certificate can
be stored on the ranks it uses, then replayed on any increasing embedding
whose valid ranks stay in the ambient window. -/
set_option autoImplicit false

namespace PacketSixteen
open Finset

def Block.reindex (f : ℕ → ℕ) (b : Block) : Block :=
  ⟨f b.i, f b.u, f b.t, f b.s, f b.v, f b.j⟩

def Family.reindex (f : ℕ → ℕ) (S : Family) : Family :=
  S.image (Block.reindex f)

variable {f : ℕ → ℕ} {S : Family} {i j a b : ℕ}

lemma mem_reindex {p : Block} (h : p ∈ S) :
    p.reindex f ∈ Family.reindex f S :=
  mem_image_of_mem _ h

theorem Triple.reindex {t : ℕ} (h : Triple S i t j) :
    Triple (Family.reindex f S) (f i) (f t) (f j) := by
  obtain ⟨p,hp,h⟩ := h
  refine ⟨p.reindex f, mem_reindex hp, ?_⟩
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,rfl⟩

theorem Equal.reindex (hf : StrictMono f) (h : Equal S i j a b) :
    Equal (Family.reindex f S) (f i) (f j) (f a) (f b) := by
  induction h with
  | refl => exact .refl _ _
  | ap t => exact .ap t.reindex
  | paired hp => exact .paired (mem_reindex hp)
  | fourth hp lt => exact .fourth (mem_reindex hp) (hf lt)
  | symm _ ih => exact .symm ih
  | trans _ _ p q => exact .trans p q
  | swap _ ih => exact .swap ih
  | add _ _ p q => exact .add p q
  | cross _ _ p q => exact .cross p q
  | half _ _ _ p q r => exact .half p q r

theorem Shorter.reindex {n m : ℕ} (hf : StrictMono f)
    (bounds : ∀ k < n, f k < m) (h : Shorter n S i j a b) :
    Shorter m (Family.reindex f S) (f i) (f j) (f a) (f b) := by
  induction h with
  | width x y => exact .width (mem_reindex x) (mem_reindex y)
  | nested l r s il br =>
    exact .nested (hf.monotone l) (hf.monotone r) (s.imp (fun e => hf e) (fun e => hf e))
      (bounds _ il) (bounds _ br)
  | move l _ r ih => exact .move (l.reindex hf) ih (r.reindex hf)
  | swap _ ih => exact .swap ih
  | chain _ _ p q => exact .chain p q
  | add _ _ p q => exact .add p q
  | half l r _ ih => exact .half (l.reindex hf) (r.reindex hf) ih

theorem Clash.reindex {n m : ℕ} (hf : StrictMono f)
    (bounds : ∀ k < n, f k < m) (h : Clash n S) :
    Clash m (Family.reindex f S) := by
  have np {i j a b : ℕ} (ne : (i,j) ≠ (a,b)) :
      (f i,f j) ≠ (f a,f b) := by
    intro e
    exact ne (Prod.ext (hf.injective (congrArg Prod.fst e))
      (hf.injective (congrArg Prod.snd e)))
  cases h with
  | linear cert =>
    refine .linear fun x mono rows => cert (x ∘ f) ?_ ?_
    · exact fun i j ij bound => mono (f i) (f j) (hf ij) (bounds j bound)
    · intro q hq
      simpa only [RowEquations, Block.reindex, Function.comp_apply] using
        rows (q.reindex f) (mem_reindex hq)
  | cycle h => exact .cycle (h.reindex hf bounds)
  | nested h l r s ij bn =>
    exact .nested (h.reindex hf) (hf.monotone l) (hf.monotone r)
      (s.imp (fun e => hf e) (fun e => hf e)) (hf ij) (bounds _ bn)
  | left h p q ne =>
    obtain ⟨c,hc,rfl,rfl⟩ := p
    obtain ⟨d,hd,rfl,rfl⟩ := q
    exact .left (h.reindex hf) ⟨c.reindex f,mem_reindex hc,rfl,rfl⟩
      ⟨d.reindex f,mem_reindex hd,rfl,rfl⟩ (np ne)
  | right h p q ne =>
    obtain ⟨c,hc,rfl,rfl⟩ := p
    obtain ⟨d,hd,rfl,rfl⟩ := q
    exact .right (h.reindex hf) ⟨c.reindex f,mem_reindex hc,rfl,rfl⟩
      ⟨d.reindex f,mem_reindex hd,rfl,rfl⟩ (np ne)
  | @steps b d hb hd ne forced =>
    refine .steps (mem_reindex hb) (mem_reindex hd) ?_ fun y rows => ?_
    · intro e
      apply ne
      cases b; cases d
      simp only [Block.reindex, Block.mk.injEq] at e
      obtain ⟨e1,e2,e3,e4,e5,e6⟩ := e
      rw [hf.injective e1, hf.injective e2, hf.injective e3, hf.injective e4,
        hf.injective e5, hf.injective e6]
    · exact forced (y ∘ f) fun q hq => by
        simpa only [RowEquations, Block.reindex, Function.comp_apply] using
          rows (q.reindex f) (mem_reindex hq)

/-- Eight-rank normal form of the four-row width obstruction. -/
def widthTemplate : Family :=
  {⟨0,3,6,0,3,6⟩, ⟨1,3,5,3,5,6⟩,
    ⟨0,5,7,0,5,7⟩, ⟨2,4,6,2,4,6⟩}

theorem widthTemplate_clash : Clash 8 widthTemplate := by
  have p : Block.mk 0 3 6 0 3 6 ∈ widthTemplate := by decide +kernel
  have q : Block.mk 1 3 5 3 5 6 ∈ widthTemplate := by decide +kernel
  have f : Block.mk 0 5 7 0 5 7 ∈ widthTemplate := by decide +kernel
  have d : Block.mk 2 4 6 2 4 6 ∈ widthTemplate := by decide +kernel
  exact width_rectangle (i:=0) (t:=3) (j:=6) (a:=1) (b:=5)
    ⟨_,p,.inl ⟨rfl,rfl,rfl⟩⟩ ⟨_,q,.inl ⟨rfl,rfl,rfl⟩⟩ ⟨_,f,rfl,rfl⟩
    d (by decide) (by decide) (by decide) (by decide)

/-- For four-hit rows with a shared first mark, the second-mark order
determines the last-mark order. This can reject a pair before branching. -/
theorem four_hit_order_clash {n : ℕ} {p q : Block}
    (hp : p ∈ S) (hq : q ∈ S) (hp4 : p.t = p.v) (hq4 : q.t = q.v)
    (start : p.i = q.i) (u : p.u < q.u) (ends : q.j ≤ p.j)
    (bu : q.u < n) (bj : p.j < n) : Clash n S := by
  refine .linear fun x mono rows => ?_
  obtain ⟨a, hpa, hpb, _, hpd⟩ := rows p hp
  obtain ⟨b, hqa, hqb, _, hqd⟩ := rows q hq
  rw [start] at hpa
  rw [hp4] at hpb
  rw [hq4] at hqb
  have ux := mono p.u q.u u bu
  have jx : x q.j ≤ x p.j := by
    rcases lt_or_eq_of_le ends with h | h
    · exact (mono _ _ h bj).le
    · rw [h]
  omega

/-- Seven-rank normal form for the inversely ordered pair in the
four-row positive-gap control. -/
def fourHitTemplate : Family := {⟨0,2,4,2,4,5⟩, ⟨0,1,3,1,3,6⟩}

theorem fourHitTemplate_clash : Clash 7 fourHitTemplate := by
  have p : Block.mk 0 1 3 1 3 6 ∈ fourHitTemplate := by decide +kernel
  have q : Block.mk 0 2 4 2 4 5 ∈ fourHitTemplate := by decide +kernel
  exact four_hit_order_clash p q rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide)

/-- A four-row positive-gap certificate retained as a solver regression. -/
def positiveGapTemplate : Family :=
  {⟨1,4,7,4,7,8⟩, ⟨1,3,6,3,6,9⟩, ⟨2,5,8,2,5,8⟩, ⟨0,5,9,0,5,9⟩}

theorem positiveGapTemplate_clash : Clash 10 positiveGapTemplate := by
  refine .linear fun x mono rows => ?_
  obtain ⟨a, ha⟩ := rows ⟨1,4,7,4,7,8⟩ (by decide +kernel)
  obtain ⟨b, hb⟩ := rows ⟨1,3,6,3,6,9⟩ (by decide +kernel)
  obtain ⟨c, hc⟩ := rows ⟨2,5,8,2,5,8⟩ (by decide +kernel)
  obtain ⟨d, hd⟩ := rows ⟨0,5,9,0,5,9⟩ (by decide +kernel)
  simp only at ha hb hc hd
  have hgap : (x 2 - x 0) + 3 * (x 4 - x 3) = 0 := by omega
  have p := mono 0 2 (by decide) (by decide)
  have q := mono 3 4 (by decide) (by decide)
  omega

private def widthCore : Family :=
  {⟨2,5,10,2,5,10⟩, ⟨3,5,8,5,8,10⟩,
    ⟨2,8,12,2,8,12⟩, ⟨4,7,10,4,7,10⟩}

private def insertThree (i : ℕ) : ℕ := if i < 9 then i else i + 3

/-- Test a nonuniform change of ranks, not just a translation or dilation. -/
theorem inserted_gap_control : Clash 18 (Family.reindex insertThree widthCore) := by
  have w : Clash 15 widthCore :=
    control_core (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hm : StrictMono insertThree := by
    intro i j h
    change i < j at h
    unfold insertThree
    split <;> split <;> omega
  exact w.reindex hm (by intro i hi; unfold insertThree; split <;> omega)

end PacketSixteen

#print axioms PacketSixteen.Equal.reindex
#print axioms PacketSixteen.Shorter.reindex
#print axioms PacketSixteen.Clash.reindex
#print axioms PacketSixteen.inserted_gap_control
#print axioms PacketSixteen.widthTemplate_clash

#print axioms PacketSixteen.positiveGapTemplate_clash
#print axioms PacketSixteen.four_hit_order_clash
#print axioms PacketSixteen.fourHitTemplate_clash
