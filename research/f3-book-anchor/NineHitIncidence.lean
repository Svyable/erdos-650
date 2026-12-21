import NineHitCharge
set_option warningAsError true
set_option autoImplicit false

namespace Erdos650NineHit

/-- A charge touching either half-anchor-lattice vertex has to be short. -/
theorem half_lattice_charge_is_short {N d f a b : Int}
    (h : OffCharge N d f a b) (hne : ¬ d ∣ 2 * f)
    (hh : (d ∣ 2 * a) ∨ (d ∣ 2 * b)) : Short N (b - a) := by
  rcases h.2.2.2.1 with ⟨hs, heq⟩ | ⟨_, _, _, heq⟩
  · simpa [heq] using hs
  · have hmid := h.2.2.2.2 heq
    have ha : d ∣ 2 * a := by
      rcases hh with ha | hb
      · exact ha
      · have hab := Int.dvd_add hmid hmid
        have hab' := Int.dvd_add hab hab
        exact (show ((a + f) + (a + f)) + ((a + f) + (a + f)) - 2 * b =
          2 * a by omega) ▸ Int.dvd_sub hab' hb
    exact False.elim (offCharge_long_avoids_half_lattice h hne heq ha)

/-- Work with an unoriented edge, without discarding its unique signed charge. -/
def IncidentCharge (N d a b : Int) : Prop :=
  ∃ f, (¬ d ∣ 2 * f) ∧ (OffCharge N d f a b ∨ OffCharge N d f b a)

theorem incident_half_lattice_short {N d a b : Int}
    (h : IncidentCharge N d a b) (ha : d ∣ 2 * a) : ShortEdge N a b := by
  obtain ⟨f, hf, hab | hba⟩ := h
  · exact Or.inl (half_lattice_charge_is_short hab hf (Or.inl ha))
  · exact Or.inr (half_lattice_charge_is_short hba hf (Or.inr ha))

/-- A regular 3:2 triple cannot have one mark charged to all three fixed marks. -/
theorem regular_triple_forbids_full_incidence {N d a x : Int}
    (hd : 0 < d) (hlo : 3 * d ≤ N) (hhi : 3 * N ≤ 10 * d)
    (ha : d ∣ 2 * a) (h₀ : IncidentCharge N d a x)
    (h₁ : IncidentCharge N d (a + 3*d) x)
    (h₂ : IncidentCharge N d (a + 6*d) x) : False := by
  have mulD (k : Int) : d ∣ 2 * (a + k * d) := by
    have hkd : d ∣ 2 * (k * d) := by
      exact ⟨2 * k, by simp [Int.mul_assoc, Int.mul_comm]⟩
    rw [Int.mul_add]
    exact Int.dvd_add ha hkd
  have s₀ := incident_half_lattice_short h₀ ha
  have s₁ := incident_half_lattice_short h₁ (mulD 3)
  have s₂ := incident_half_lattice_short h₂ (mulD 6)
  apply regular_no_full_neighbor (x := x - a) hd hlo hhi
  unfold FullShort ShortEdge Short at *
  omega

theorem incident_is_edge {N d a b : Int} (h : IncidentCharge N d a b) : Edge N a b := by
  obtain ⟨_, _, hab | hba⟩ := h
  · exact Or.inl (encoded_gap_admissible hab.2.2.2.1)
  · exact Or.inr (encoded_gap_admissible hba.2.2.2.1)

/-- At the seam a full-neighbor pair cannot itself carry a charge. -/
theorem seam_full_neighbors_forbid_incidence {d a b m x y : Int}
    (hd : 0 < d) (hs : BoundaryShape d a b)
    (hm : d ∣ 2 * m) (ha : d ∣ 2 * (m+a)) (hb : d ∣ 2 * (m+b))
    (hx₀ : IncidentCharge (3*d) d m x)
    (hx₁ : IncidentCharge (3*d) d (m+a) x)
    (hx₂ : IncidentCharge (3*d) d (m+b) x)
    (hy₀ : IncidentCharge (3*d) d m y)
    (hy₁ : IncidentCharge (3*d) d (m+a) y)
    (hy₂ : IncidentCharge (3*d) d (m+b) y) :
    ¬ IncidentCharge (3*d) d x y := by
  have hs' (z : Int) (h₀ : IncidentCharge (3*d) d m z)
      (h₁ : IncidentCharge (3*d) d (m+a) z)
      (h₂ : IncidentCharge (3*d) d (m+b) z) : FullShort (3*d) a b (z-m) := by
    have s₀ := incident_half_lattice_short h₀ hm
    have s₁ := incident_half_lattice_short h₁ ha
    have s₂ := incident_half_lattice_short h₂ hb
    unfold FullShort ShortEdge Short at *
    omega
  intro hxy
  have he := incident_is_edge hxy
  apply boundary_no_edge hd hs (hs' x hx₀ hx₁ hx₂) (hs' y hy₀ hy₁ hy₂)
  unfold Edge Gap Short at *
  omega

#print axioms half_lattice_charge_is_short
#print axioms incident_half_lattice_short
#print axioms regular_triple_forbids_full_incidence
#print axioms incident_is_edge
#print axioms seam_full_neighbors_forbid_incidence
end Erdos650NineHit
