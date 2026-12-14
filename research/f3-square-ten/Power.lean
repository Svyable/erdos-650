import Bands

/-! Hall transfer with no constant loss after deleting the single endpoint label. -/
namespace Erdos650Three
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem neighborhood_power (N : ℕ) (A : Finset ℕ) (hA : A⊆Finset.Icc 1 N)
    (x : ℝ) (hx : 1≤x) (S : Finset A) :
    6424*(S.card-1)^6 ≤ (S.biUnion fun a => Neighbors N x a.val).card^11 := by
  exact neighborhood_apply (fun s g => 6424*(s-1)^6 ≤ g^11)
    Erdos650Twelve.window_projection
    (fun _ _ _ h e => e.trans (Nat.pow_le_pow_left h 11)) N A hA x hx S

/-- The ratio (s−1)/g cannot increase upon adding m−s to both sides
of a deficient Hall subset. -/
theorem power_deficit {m r s g : ℕ} (hs : s ≤ m) (hg : 0 < g)
    (cost : 6424*(s-1)^6 ≤ g^11) (target : (r-1)^11 < 6424*(m-1)^6) :
    s ≤ g+(m-r) := by
  by_contra! bad
  have gs : g ≤ s-1 := by omega
  have gr : g+(m-s) ≤ r-1 := by omega
  have ratio : (m-1)*g ≤ (s-1)*(r-1) := by
    rw [show m-1 = (s-1)+(m-s) by omega,add_mul]
    nlinarith [Nat.mul_le_mul_left (m-s) gs,Nat.mul_le_mul_left (s-1) gr]
  have key : 6424*(m-1)^6 ≤ (r-1)^11 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < g^6 by positivity)
    calc
      g^6*(6424*(m-1)^6) = 6424*((m-1)*g)^6 := by ring
      _ ≤ 6424*((s-1)*(r-1))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _)
      _ = (6424*(s-1)^6)*(r-1)^6 := by ring
      _ ≤ g^11*(r-1)^6 := Nat.mul_le_mul_right _ cost
      _ = g^6*(g^5*(r-1)^6) := by ring
      _ ≤ g^6*((r-1)^5*(r-1)^6) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring
  exact target.not_ge key

theorem good_power {m r : ℕ} (hr : r ≤ m) (goal : (r-1)^11 < 6424*(m-1)^6) :
    Good m r := by
  exact good_apply hr (fun s g => 6424*(s-1)^6 ≤ g^11) Erdos650Twelve.window_projection
    (fun _ _ _ h e => e.trans (Nat.pow_le_pow_left h 11))
    (fun hs hg e => power_deficit hs hg e goal)

/-- An explicit bound for every open interval of length 3N. -/
theorem f3_power (m : ℕ) (hm : 6 ≤ m) : 6424*(m-1)^6 ≤ (f3 m)^11 := by
  by_contra! hn
  have lt : f3 m < m := by
    by_contra! he
    apply hn.not_ge
    calc
      6424*(m-1)^6 ≤ m^5*m^6 := Nat.mul_le_mul
        (le_trans (show 6424 ≤ 6^5 by decide) (Nat.pow_le_pow_left hm _))
        (Nat.pow_le_pow_left (by omega) _)
      _ = m^11 := by ring
      _ ≤ _ := Nat.pow_le_pow_left he _
  have hh : Good m (f3 m+1) := good_power lt (by simpa using hn)
  have hh' : f3 m+1 ≤ f3 m := le_csSup (s := {r : ℕ | Good m r})
    ⟨m,fun _ h => good_le h⟩ hh
  omega

theorem f3_both (m : ℕ) (hm : 9 ≤ m) :
    10*m ≤ (f3 m)^2 + 11 ∧ 6424*(m-1)^6 ≤ (f3 m)^11 :=
  ⟨f3_square_ten m hm,f3_power m (by omega)⟩

theorem million : Good 1000000 4159 := good_power (by decide) (by decide)

end Erdos650Three
#print axioms Erdos650Three.neighborhood_power
#print axioms Erdos650Three.power_deficit
#print axioms Erdos650Three.good_power
#print axioms Erdos650Three.f3_power
#print axioms Erdos650Three.f3_both
#print axioms Erdos650Three.million
