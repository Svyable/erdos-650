import IntervalPairs
import TripleCollapse
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin

namespace Erdos650F3Interval
open Finset

theorem budget_lower (N t : ℕ) (S : Finset ℕ) :
    3*S.card ≤ (∑ a ∈ S, budget N t a)+2 := by
  have hsum : (∑ a ∈ S, (3 : ℕ)) ≤
      ∑ a ∈ S, (budget N t a+2*(if a=N then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro a _
    unfold budget
    split <;> try omega
    split <;> try omega
    split <;> omega
  have hc : (S.filter fun a => a=N).card ≤ 1 := by
    calc
      _ ≤ ({N} : Finset ℕ).card := Finset.card_le_card (by
        intro a ha
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2)
      _ = 1 := by simp
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_boole] at hsum
  simp at hsum
  omega

theorem good_lower (N t : ℕ) (S : Finset ℕ) :
    5*S.card ≤ (∑ a ∈ S, budget N t a)+
      2*(S.filter (good N t)).card+5 := by
  have hsum : (∑ a ∈ S, (5 : ℕ)) ≤
      ∑ a ∈ S, (budget N t a+2*(if good N t a then 1 else 0)+
        4*(if a=N then 1 else 0)+(if 2*a=N then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases h1 : a=N <;> by_cases h2 : 2*a=N <;>
      by_cases h3 : good N t a <;> simp [budget,h1,h2,h3] <;> omega
  have hc : (S.filter fun a => a=N).card ≤ 1 := by
    calc
      _ ≤ ({N} : Finset ℕ).card := Finset.card_le_card (by
        intro a ha
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2)
      _ = 1 := by simp
  have hm : (S.filter fun a => 2*a=N).card ≤ 1 := by
    calc
      _ ≤ ({N/2} : Finset ℕ).card := Finset.card_le_card (by
        intro a ha
        apply Finset.mem_singleton.mpr
        have h := (Finset.mem_filter.mp ha).2
        omega)
      _ = 1 := by simp
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_boole] at hsum
  simp at hsum
  have heq : (S.filter (fun a => good N t a)).card = (S.filter (good N t)).card := by
    congr 1
  rw [heq] at hsum
  omega

def triple (t a : ℕ) : (ℤ × ℤ) × ℤ :=
  ((start t a, (start t a + a : ℕ)), (start t a + 2*a : ℕ))

theorem triple_inj (t : ℕ) : Function.Injective (triple t) := by
  intro a b he
  have h1 := congrArg (fun p : (ℤ × ℤ) × ℤ => p.1.1) he
  have h2 := congrArg (fun p : (ℤ × ℤ) × ℤ => p.1.2) he
  simp only [triple] at h1 h2
  exact_mod_cast (show (a : ℤ) = b by push_cast at h2; omega)

theorem good_triple_bounds {N t a : ℕ} (ha : 0<a) (hg : good N t a) :
    t < start t a ∧ start t a ≤ t+N ∧
    t+N < start t a+a ∧ start t a+a ≤ t+2*N ∧
    t+2*N < start t a+2*a ∧ start t a+2*a < t+3*N := by
  obtain ⟨hlo,hup⟩ := start_bounds t a ha
  unfold good at hg
  omega

theorem good_card_lt_six {N t : ℕ} (S : Finset ℕ)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N)
    (hG : (neigh N t S).card = 8) :
    (S.filter (good N t)).card < 6 := by
  classical
  let G := neigh N t S
  let L0 := G.filter (fun b => b≤t+N)
  let M0 := G.filter (fun b => t+N<b ∧ b≤t+2*N)
  let R0 := G.filter (fun b => t+2*N<b)
  let L := L0.image (fun b : ℕ => (b : ℤ))
  let M := M0.image (fun b : ℕ => (b : ℤ))
  let R := R0.image (fun b : ℕ => (b : ℤ))
  let T := (S.filter (good N t)).image (triple t)
  have hcardT : T.card = (S.filter (good N t)).card :=
    Finset.card_image_of_injective _ (triple_inj t)
  have hpart : L0.card + M0.card + R0.card = G.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := G) (fun b => b≤t+N)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := G.filter (fun b => ¬ b≤t+N)) (fun b => b≤t+2*N)
    have hM : (G.filter (fun b => ¬ b≤t+N)).filter (fun b => b≤t+2*N) = M0 := by
      ext b
      simp [M0,and_assoc]
    have hR : (G.filter (fun b => ¬ b≤t+N)).filter (fun b => ¬ b≤t+2*N) = R0 := by
      ext b
      simp only [Finset.mem_filter, R0, not_le]
      constructor
      · rintro ⟨⟨hb,_⟩,h⟩
        exact ⟨hb,h⟩
      · rintro ⟨hb,h⟩
        exact ⟨⟨hb,by omega⟩,h⟩
    rw [hM,hR] at h2
    change L0.card + (G.filter (fun b => ¬ b≤t+N)).card = G.card at h1
    omega
  have hcard : L.card + M.card + R.card = 8 := by
    have hinj : Function.Injective (fun b : ℕ => (b : ℤ)) := Int.ofNat_injective
    simp only [L,M,R,Finset.card_image_of_injective _ hinj]
    exact hpart.trans hG
  have ht : ∀ z ∈ T, z.1.1 ∈ L ∧ z.1.2 ∈ M ∧ z.2 ∈ R ∧
      z.1.1+z.2=2*z.1.2 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨haS,hg⟩ := Finset.mem_filter.mp ha
    obtain ⟨hl,hlN,hm,hmN,hr,hrN⟩ :=
      good_triple_bounds (hS a haS).1 hg
    have hmem : ∀ b : ℕ, t<b → b<t+3*N → a∣b → b∈G := by
      intro b h1 h2 hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1,h2⟩,a,haS,hd⟩
    have hd : a∣start t a := dvd_mul_left _ _
    have hd1 : a∣start t a+a := Nat.dvd_add hd (dvd_refl _)
    have hd2 : a∣start t a+2*a := Nat.dvd_add hd (dvd_mul_left _ _)
    refine ⟨?_,?_,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨start t a,Finset.mem_filter.mpr
        ⟨hmem _ hl (by omega) hd,hlN⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨start t a+a,Finset.mem_filter.mpr
        ⟨hmem _ (by omega) (by omega) hd1,hm,hmN⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨start t a+2*a,Finset.mem_filter.mpr
        ⟨hmem _ (by omega) hrN hd2,hr⟩,rfl⟩
    · simp only [triple]
      push_cast
      ring
  have h := Erdos650F3.no_six_arithmetic_triples L M R T ht hcard
  rwa [hcardT] at h

theorem choose_obstruction {s g P : ℕ} (hs : s≤9) (hg : g<s)
    (hb : 3*s≤P+2) (hp : P≤g.choose 2) : s=9 ∧ g=8 := by
  have hg8 : g≤8 := by omega
  interval_cases g <;> norm_num [Nat.choose] at hp <;> omega

theorem hall_neighborhood {N t : ℕ} (S : Finset ℕ)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) (hs : S.card ≤ 9) :
    S.card ≤ (neigh N t S).card := by
  by_contra! hbad
  have hp := pair_budget (t := t) S hS
  have hb := budget_lower N t S
  have hcases := choose_obstruction hs hbad hb hp
  have hgood := good_lower N t S
  have hlt := good_card_lt_six S hS hcases.2
  rw [hcases.2] at hp
  norm_num [Nat.choose] at hp
  omega

#print axioms budget_lower
#print axioms good_lower
#print axioms good_card_lt_six
#print axioms hall_neighborhood
end Erdos650F3Interval
