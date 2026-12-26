import CommonDifferences
import WidthBands

/-! Finite transfer from signed differences to open-window matching.
The three position sets incur separate costs even after tensoring. -/
set_option autoImplicit false
namespace Erdos650Three
open Finset Erdos1097

theorem DigitKit.width_budget {r m n : ℕ} (H : DigitKit r m)
    {c : ℝ} (hc : c < 4) (k : ℕ) (hn : n ≤ m^k) :
    widthRank c n ≤ H.U.card^k + H.V.card^k + H.W.card^k := by
  obtain ⟨A,B,C,D,p,ha,hb,he,hd,hp⟩ := H.bandPowers k
  obtain ⟨T,ht,hsize⟩ := exists_subset_card_eq (show n ≤ D.card by omega)
  have h := width_three_bands hc T A B C p (fun d h => hp d (ht h))
  rw [hsize] at h
  omega

theorem DigitKit.width_uniform {r m n : ℕ} (H : DigitKit r m)
    {c : ℝ} (hc : c < 4) (k : ℕ) (hn : n ≤ m^k) :
    widthRank c n ≤ 3 * r^k := by
  have h := H.width_budget hc k hn
  have ha := Nat.pow_le_pow_left H.first k
  have hb := Nat.pow_le_pow_left H.middle k
  have he := Nat.pow_le_pow_left H.last k
  omega

theorem finite_projection_width (G : Finset (ℤ × ℤ)) {r n : ℕ}
    (h : (differences G).Nonempty)
    (hx : (G.image Prod.fst).card ≤ r)
    (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1 + z.2)).card ≤ r)
    {c : ℝ} (hc : c < 4) (k : ℕ) (hn : n ≤ (differences G).card^k) :
    widthRank c n ≤ 3 * r^k := by
  obtain ⟨H⟩ := digitKit_of_projections G r h hx hy hs
  exact H.width_uniform hc k hn

/-- The diagonal supplies the extra digit. Both signs count. -/
theorem common_differences_power (A : Finset ℤ) (ha : A.Nonempty)
    {c : ℝ} (hc : c < 4) (k n : ℕ)
    (hn : n ≤ ((CommonDifferencesThreeTermAP A).ncard + 1)^k) :
    widthRank c n ≤ 3 * A.card^k := by
  obtain ⟨G,he,hx,hy,hs⟩ := endpoint_count A ha
  rw [← he] at hn
  exact finite_projection_width G (card_pos.mp (by omega)) hx hy hs hc k hn

theorem signed_kit_width {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : c < 4)
    (k n : ℕ) (hn : n ≤ (2*m+1)^k) :
    widthRank c n ≤ 3 * K m ^ k := by
  obtain ⟨G,he,hx,hy,hs⟩ := signed_kit_projections hm
  rw [← he] at hn
  exact finite_projection_width G (card_pos.mp (by omega)) hx hy hs hc k hn

theorem twenty_width {c : ℝ} (hc : c < 4) (k : ℕ) :
    widthRank c (20^k) ≤ 3 * 6^k :=
  twenty.width_uniform hc k le_rfl

theorem f3_twenty_le_eighteen : f3 20 ≤ 18 := by
  simpa only [widthRank_three,pow_one] using twenty_width (c:=3) (by norm_num) 1

def quarterDigits : DigitKit 7 25 where
  radix := 52
  pos := by decide
  U := {0,4,14,20,28,30,34}
  V := {43,46,48,50,51,53,58}
  W := {66,72,82,86,88,96,102}
  gaps := {16,18,19,21,22,23,24,26,28,29,30,31,33,34,36,37,38,39,42,43,44,46,48,49,51}
  start := fun d =>
    if d ∈ ({43,48,51} : Finset ℕ) then 0 else
    if d ∈ ({39,42,46,49} : Finset ℕ) then 4 else
    if d ∈ ({29,34,36,37,44} : Finset ℕ) then 14 else
    if d ∈ ({23,26,31,33,38} : Finset ℕ) then 20 else
    if d ∈ ({22,30} : Finset ℕ) then 28 else
    if d ∈ ({18,21,28} : Finset ℕ) then 30 else 34
  first := by decide
  middle := by decide
  last := by decide
  size := by decide
  valid := by decide

theorem quarter_width {c : ℝ} (hc : c < 4) (k n : ℕ) (hn : n ≤ 25^k) :
    widthRank c n ≤ 7^k + 7^k + 7^k := by
  have h := quarterDigits.width_budget hc k hn
  rw [show quarterDigits.U.card = 7 by decide,
    show quarterDigits.V.card = 7 by decide,
    show quarterDigits.W.card = 7 by decide] at h
  exact h

def unevenDigits : DigitKit 8 28 where
  radix := 44
  pos := by decide
  U := {10,14,16,20,32,36,38,42}
  V := {42,44,45,47,53,55,58}
  W := {52,68,70,74,78,80,96}
  gaps := {5,7,8,10,13,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,38,41,43}
  start := fun d =>
    if d ∈ ({32,34,35,43} : Finset ℕ) then 10 else
    if d ∈ ({28,30,33,41} : Finset ℕ) then 14 else
    if d ∈ ({26,29,31} : Finset ℕ) then 16 else
    if d ∈ ({24,25,27,38} : Finset ℕ) then 20 else
    if d ∈ ({10,21,23} : Finset ℕ) then 32 else
    if d ∈ ({8,17,19,22} : Finset ℕ) then 36 else
    if d ∈ ({7,15,20} : Finset ℕ) then 38 else 42
  first := by decide
  middle := by decide
  last := by decide
  size := by decide
  valid := by decide

theorem uneven_width {c : ℝ} (hc : c < 4) (k n : ℕ) (hn : n ≤ 28^k) :
    widthRank c n ≤ 8^k + 7^k + 7^k := by
  have h := unevenDigits.width_budget hc k hn
  rw [show unevenDigits.U.card = 8 by decide,
    show unevenDigits.V.card = 7 by decide,
    show unevenDigits.W.card = 7 by decide] at h
  exact h

def octetDigits : DigitKit 8 34 where
  radix := 50
  pos := by decide
  U := {4,6,18,20,26,28,40,42}
  V := {42,43,49,50,53,54,60,61}
  W := {58,64,66,78,80,82,94,102}
  gaps := {8,9,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,41,42,44,45,48,49}
  start := fun d =>
    if d ∈ ({38,39,45,49} : Finset ℕ) then 4 else
    if d ∈ ({36,37,44,48} : Finset ℕ) then 6 else
    if d ∈ ({24,31,32,42} : Finset ℕ) then 18 else
    if d ∈ ({22,23,29,30,41} : Finset ℕ) then 20 else
    if d ∈ ({16,27,28,34} : Finset ℕ) then 26 else
    if d ∈ ({15,25,26,33} : Finset ℕ) then 28 else
    if d ∈ ({9,13,20,21} : Finset ℕ) then 40 else 42
  first := by decide
  middle := by decide
  last := by decide
  size := by decide
  valid := by decide

theorem octet_width {c : ℝ} (hc : c < 4) (k n : ℕ) (hn : n ≤ 34^k) :
    widthRank c n ≤ 8^k + 8^k + 8^k := by
  have h := octetDigits.width_budget hc k hn
  rw [show octetDigits.U.card = 8 by decide,
    show octetDigits.V.card = 8 by decide,
    show octetDigits.W.card = 8 by decide] at h
  exact h

def fortyDigits : DigitKit 11 40 where
  radix := 47
  pos := by decide
  U := {8,12,14,18,32,36,38,42}
  V := {42,44,45,47,54,56,57,59}
  W := {46,52,56,70,72,76,80,82,94,96,100}
  gaps := {2,4,5,7,8,9,10,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46}
  start := fun d =>
    if d ∈ ({34,36,37,46} : Finset ℕ) then 8 else
    if d ∈ ({30,32,35,42,44} : Finset ℕ) then 12 else
    if d ∈ ({28,31,33,40,43} : Finset ℕ) then 14 else
    if d ∈ ({26,27,29,38,39,41} : Finset ℕ) then 18 else
    if d ∈ ({10,12,22,24,25} : Finset ℕ) then 32 else
    if d ∈ ({8,18,20,23} : Finset ℕ) then 36 else
    if d ∈ ({4,7,9,16,19,21} : Finset ℕ) then 38 else 42
  first := by decide
  middle := by decide
  last := by decide
  size := by decide
  valid := by decide

theorem forty_width {c : ℝ} (hc : c < 4) (k n : ℕ) (hn : n ≤ 40^k) :
    widthRank c n ≤ 8^k + 8^k + 11^k := by
  have h := fortyDigits.width_budget hc k hn
  rw [show fortyDigits.U.card = 8 by decide,
    show fortyDigits.V.card = 8 by decide,
    show fortyDigits.W.card = 11 by decide] at h
  exact h

def fortyFourDigits : DigitKit 10 44 where
  radix := 50
  pos := by decide
  U := {0,2,10,14,16,20,28,36,40,42}
  V := {43,45,46,47,49,50,52,53,54,56}
  W := {50,58,66,70,72,76,84,92,96,98}
  gaps := {4,5,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49}
  start := fun d =>
    if d ∈ ({46,49} : Finset ℕ) then 0 else
    if d ∈ ({41,45,47,48} : Finset ℕ) then 2 else
    if d ∈ ({33,37,43,44} : Finset ℕ) then 10 else
    if d ∈ ({29,31,35,39,42} : Finset ℕ) then 14 else
    if d ∈ ({27,30,34,38,40} : Finset ℕ) then 16 else
    if d ∈ ({23,25,26,32,36} : Finset ℕ) then 20 else
    if d ∈ ({15,19,21,22,24,28} : Finset ℕ) then 28 else
    if d ∈ ({7,11,17,18,20} : Finset ℕ) then 36 else
    if d ∈ ({5,9,13,16} : Finset ℕ) then 40 else 42
  first := by decide
  middle := by decide
  last := by decide
  size := by decide
  valid := by decide

theorem fortyFour_width {c : ℝ} (hc : c < 4) (k n : ℕ) (hn : n ≤ 44^k) :
    widthRank c n ≤ 10^k + 10^k + 10^k := by
  have h := fortyFourDigits.width_budget hc k hn
  rw [show fortyFourDigits.U.card = 10 by decide,
    show fortyFourDigits.V.card = 10 by decide,
    show fortyFourDigits.W.card = 10 by decide] at h
  exact h

end Erdos650Three

#print axioms Erdos650Three.DigitKit.bandPowers
#print axioms Erdos650Three.DigitKit.width_budget
#print axioms Erdos650Three.DigitKit.width_uniform
#print axioms Erdos650Three.finite_projection_width
#print axioms Erdos650Three.common_differences_power
#print axioms Erdos650Three.signed_kit_width
#print axioms Erdos650Three.twenty_width
#print axioms Erdos650Three.f3_twenty_le_eighteen
#print axioms Erdos650Three.quarter_width
#print axioms Erdos650Three.uneven_width
#print axioms Erdos650Three.octet_width
#print axioms Erdos650Three.forty_width
#print axioms Erdos650Three.fortyFour_width
