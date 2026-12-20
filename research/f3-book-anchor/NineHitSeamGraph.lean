import NineHitIncidence
import NineHitGraph
set_option warningAsError true
set_option autoImplicit false

namespace Erdos650NineHit

/-- At the 3:2–5:2 seam, two free marks adjacent to all three fixed
marks cannot be joined by a charged edge. The partition of the free
marks is determined by the geometric incidence relation itself. -/
theorem seam_selected_charge_cap {d m a b : Nat} {free : List Nat}
    {charges : List (Nat × Nat)}
    (hd : 0 < d) (hs : BoundaryShape d a b)
    (hm : (d : Int) ∣ 2*(m : Int))
    (ha : (d : Int) ∣ 2*((m+a : Nat) : Int))
    (hb : (d : Int) ∣ 2*((m+b : Nat) : Int))
    (hfree : free.length = 3) (hnod : charges.Nodup)
    (hc : ∀ e ∈ charges,
      (∃ x ∈ [m, m+a, m+b], ∃ y ∈ free, IncidentCharge (3*d) d x y ∧
        e = canonPair x y) ∨
      (∃ x ∈ free, ∃ y ∈ free, x ≠ y ∧ IncidentCharge (3*d) d x y ∧
        e = canonPair x y)) :
    charges.length ≤ 10 := by
  classical
  let fixed := [m,m+a,m+b]
  let ok (x y : Nat) := decide (IncidentCharge (3*(d : Int)) d x y)
  have full {y : Nat} (hy : fullyAdjacent ok fixed y = true) :
      IncidentCharge (3*(d : Int)) d m y ∧
      IncidentCharge (3*(d : Int)) d (m+a : Nat) y ∧
      IncidentCharge (3*(d : Int)) d (m+b : Nat) y := by
    have hy' := List.all_eq_true.mp hy
    exact ⟨of_decide_eq_true (hy' m (by simp [fixed])),
      of_decide_eq_true (hy' (m+a) (by simp [fixed])),
      of_decide_eq_true (hy' (m+b) (by simp [fixed]))⟩
  have hgraph := selected_partition_charge_graph_cap (ok := ok) (fixed := fixed) (free := free)
    hnod (fun e he => by
      rcases hc e he with ⟨x,hx,y,hy,hxy,rfl⟩ | ⟨x,hx,y,hy,hne,hxy,rfl⟩
      · exact Or.inl ⟨x,hx,y,hy,decide_eq_true hxy,rfl⟩
      · refine Or.inr ⟨x,hx,y,hy,hne,?_,rfl⟩
        rintro ⟨hfx,hfy⟩
        obtain ⟨hx₀,hx₁,hx₂⟩ := full hfx
        obtain ⟨hy₀,hy₁,hy₂⟩ := full hfy
        have hd' : 0 < (d : Int) := by omega
        exact seam_full_neighbors_forbid_incidence hd' hs hm (by simpa using ha)
          (by simpa using hb) hx₀ (by simpa using hx₁) (by simpa using hx₂)
          hy₀ (by simpa using hy₁) (by simpa using hy₂) hxy)
  have hcard := good_bad_partition ok fixed free
  rw [hfree] at hcard
  apply three_fixed_arithmetic hcard
  simpa [fixed] using hgraph

/-- The tight boundary seam cannot supply sixteen labels from five
commensurate slots and three fixed plus three free off-anchor marks. -/
theorem seam_three_fixed_ledger {q slots charges : Nat}
    (hq : 16 ≤ q) (hs : slots ≤ 5) (hc : charges ≤ 10)
    (haccount : q ≤ slots + charges) : False := by omega

#print axioms seam_selected_charge_cap
#print axioms seam_three_fixed_ledger


/-- Restrict incidence to selected steps, retaining the strict lower bound
needed at the aligned seam. -/
def SelectedIncident (steps : List Nat) (d a b : Int) : Prop :=
  ∃ f ∈ steps, d < (f : Int) ∧ ¬ d ∣ 2*(f : Int) ∧
    (OffCharge (3*d) d f a b ∨ OffCharge (3*d) d f b a)

private theorem selected_to_gap {steps : List Nat} {d x y : Int}
    (h : SelectedIncident steps d x y) :
    StrictAnchorEdge d x y ∨ (9*d ≤ 2*(y-x) ∧ y-x ≤ 6*d) ∨
      (9*d ≤ 2*(x-y) ∧ x-y ≤ 6*d) := by
  obtain ⟨f, _, hf, _, hxy | hyx⟩ := h
  · rcases hxy.2.2.2.1 with ⟨hs, heq⟩ | ⟨h₁, h₂, h₃, heq⟩
    · unfold Short at hs
      exact Or.inl (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rcases hyx.2.2.2.1 with ⟨hs, heq⟩ | ⟨h₁, h₂, h₃, heq⟩
    · unfold Short at hs
      exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private theorem selected_fixed_short {steps : List Nat} {d x y : Int}
    (hx : d ∣ 2*x) (h : SelectedIncident steps d x y) : StrictAnchorEdge d x y := by
  obtain ⟨f, _, hf, hn, hxy | hyx⟩ := h
  · have hs := half_lattice_charge_is_short hxy hn (Or.inl hx)
    rcases hxy.2.2.2.1 with ⟨_, heq⟩ | ⟨_, _, _, heq⟩
    · unfold Short at hs
      exact Or.inl ⟨by omega, by omega⟩
    · unfold Short at hs
      exact False.elim (by omega)
  · have hs := half_lattice_charge_is_short hyx hn (Or.inr hx)
    rcases hyx.2.2.2.1 with ⟨_, heq⟩ | ⟨_, _, _, heq⟩
    · unfold Short at hs
      exact Or.inr ⟨by omega, by omega⟩
    · unfold Short at hs
      exact False.elim (by omega)

/-- Four free marks can contribute at most eleven distinct charges at
the aligned two-fixed seam, using actual selected-step incidence. -/
theorem aligned_selected_charge_cap {steps : List Nat} {d m : Nat}
    {free : List Nat} {charges : List (Nat × Nat)}
    (hm : (d : Int) ∣ 2*(m : Int)) (hfree : free.length = 4) (hnod : charges.Nodup)
    (hc : ∀ e ∈ charges,
      (∃ x ∈ [m,m+3*d], ∃ y ∈ free, SelectedIncident steps d x y ∧ e = canonPair x y) ∨
      (∃ x ∈ free, ∃ y ∈ free, x ≠ y ∧ SelectedIncident steps d x y ∧
        e = canonPair x y)) :
    charges.length ≤ 11 := by
  classical
  let fixed := [m,m+3*d]
  let ok (x y : Nat) := decide (SelectedIncident steps d x y)
  have hm' : (d : Int) ∣ 2*((m+3*d : Nat) : Int) := by
    obtain ⟨k,hk⟩ := hm
    refine ⟨k+6, ?_⟩
    simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
    omega
  have full {z : Nat} (hz : fullyAdjacent ok fixed z = true) :
      StrictAnchorEdge d 0 ((z : Int)-m) ∧
      StrictAnchorEdge d (3*d) ((z : Int)-m) := by
    have ha := List.all_eq_true.mp hz
    have h₁ := selected_fixed_short hm (of_decide_eq_true (ha m (by simp [fixed])))
    have h₂ := selected_fixed_short hm' (of_decide_eq_true (ha (m+3*d) (by simp [fixed])))
    unfold StrictAnchorEdge at *
    omega
  have hgraph := selected_partition_charge_graph_cap (ok := ok) (fixed := fixed) (free := free)
    hnod (fun e he => by
      rcases hc e he with ⟨x,hx,y,hy,hxy,rfl⟩ | ⟨x,hx,y,hy,hne,hxy,rfl⟩
      · exact Or.inl ⟨x,hx,y,hy,decide_eq_true hxy,rfl⟩
      · refine Or.inr ⟨x,hx,y,hy,hne,?_,rfl⟩
        rintro ⟨hfx,hfy⟩
        have hX := full hfx
        have hY := full hfy
        have hx := seam_two_fixed_no_edge hX.1 hX.2 hY.1 hY.2
        apply hx
        have h := selected_to_gap hxy
        unfold StrictAnchorEdge at *
        omega)
  have hcard := good_bad_partition ok fixed free
  rw [hfree] at hcard
  apply two_fixed_arithmetic hcard
  simpa [fixed] using hgraph

#print axioms aligned_selected_charge_cap

end Erdos650NineHit
