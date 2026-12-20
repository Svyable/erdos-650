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

end Erdos650NineHit
