import NineHitRealWindow

set_option autoImplicit false

namespace Erdos650NineHit

/-- If a selected row has at most nine marks, its step satisfies the
ten-step scale bound. Unlike an anchor-specific statement, this applies to
every selected row, so the dispatcher need not assume the scale bound. -/
theorem real_at_most_nine_forces_scale (x : ℝ) (N f : Nat) (labels : List Nat)
    (hx : 0 ≤ x) (hf : 0 < f) (hmem : f ∈ labels)
    (hmax : (hitRow (realWindowUnion x N labels) f).length ≤ 9) :
    3*N ≤ 10*f := by
  by_cases hs : 3*N ≤ 10*f
  · exact hs
  have hphase := (realWindow_phase_bounds x N hx).1
  have hupper : Nat.floor x + 10*f < Nat.ceil (x + 3 * (N : ℝ)) := by omega
  have hfull : ∀ v : Nat, f ∣ v → Nat.floor x < v →
      v < Nat.ceil (x + 3*(N : ℝ)) → v ∈ realWindowUnion x N labels := by
    intro v hv hlo hhi
    exact mem_windowUnion.mpr ⟨hlo, hhi, f, hmem, hv⟩
  have hten := at_least_n_hits (n := 10) hf hupper hfull
  omega

/-- Enter the minimum-step part of the argument using actual row sizes:
nine is the maximum selected hit count. The separate geometry/charge
branches still need to establish the required scale for the anchor. -/
theorem real_maximal_nine_anchor_minimum (x : ℝ) (N d : Nat) (labels : List Nat)
    (hx : 0 ≤ x) (hpos : ∀ f ∈ labels, 0 < f)
    (hmax : ∀ f ∈ labels, (hitRow (realWindowUnion x N labels) f).length ≤ 9)
    (hdscale : 3*d ≤ N) (hcard : (realWindowUnion x N labels).length ≤ 15)
    (h9 : 9 ≤ (hitRow (realWindowUnion x N labels) d).length) :
    ∀ f ∈ labels, d ≤ f := by
  apply real_nine_hit_anchor_minimum x N d labels hx _ hdscale hcard h9
  intro f hf
  exact ⟨hpos f hf, real_at_most_nine_forces_scale x N f labels hx (hpos f hf) hf (hmax f hf)⟩

#print axioms real_at_most_nine_forces_scale
#print axioms real_maximal_nine_anchor_minimum

end Erdos650NineHit
