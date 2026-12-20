import NineHitIncidence
import NineHitGraph
set_option warningAsError true
set_option autoImplicit false

namespace Erdos650NineHit

/-- Direct regular-case cardinal bridge: the arithmetic no-full-neighbor
statement gives a nine-edge cap on every chosen charge set. -/
theorem regular_selected_charge_cap {N d a : Nat} {free : List Nat} {charges : List (Nat × Nat)}
    (hd : 0 < d) (hlo : 3*d ≤ N) (hhi : 3*N ≤ 10*d)
    (ha : (d : Int) ∣ 2*(a : Int)) (hfree : free.length = 3) (hnod : charges.Nodup)
    (hc : ∀ e ∈ charges,
      (∃ x ∈ [a, a+3*d, a+6*d], ∃ y ∈ free,
        IncidentCharge N d x y ∧ e = canonPair x y) ∨
      (∃ x ∈ free, ∃ y ∈ free, x ≠ y ∧ e = canonPair x y)) :
    charges.length ≤ 9 := by
  classical
  let fixed := [a, a+3*d, a+6*d]
  let ok (x y : Nat) := decide (IncidentCharge N d x y)
  have hbad : ∀ y ∈ free, ∃ x ∈ fixed, ok x y = false := by
    intro y _
    apply Classical.byContradiction
    intro hn
    have hall : ∀ x ∈ fixed, ok x y = true := by
      intro x hx
      cases hxy : ok x y
      · exact (hn ⟨x,hx,hxy⟩).elim
      · rfl
    have h₀ : IncidentCharge N d a y := of_decide_eq_true (hall a (by simp [fixed]))
    have h₁ : IncidentCharge N d (a+3*d : Nat) y :=
      of_decide_eq_true (hall _ (by simp [fixed]))
    have h₂ : IncidentCharge N d (a+6*d : Nat) y :=
      of_decide_eq_true (hall _ (by simp [fixed]))
    have hd' : 0 < (d : Int) := by omega
    have hlo' : 3*(d : Int) ≤ (N : Int) := by omega
    have hhi' : 3*(N : Int) ≤ 10*(d : Int) := by omega
    exact regular_triple_forbids_full_incidence hd' hlo' hhi' ha h₀
      (by simpa using h₁) (by simpa using h₂)
  have hgraph := selected_charge_graph_cap (good := []) (bad := free) (fixed := fixed) hnod hbad
    (fun e he => by
      rcases hc e he with ⟨x,hx,y,hy,hxy,rfl⟩ | ⟨x,hx,y,hy,hne,rfl⟩
      · exact Or.inl ⟨x,hx,y,by simpa using hy,decide_eq_true hxy,rfl⟩
      · exact Or.inr (Or.inr ⟨x,hx,y,hy,hne,rfl⟩))
  simpa [fixed, hfree, triangular] using hgraph

#print axioms regular_selected_charge_cap

end Erdos650NineHit
