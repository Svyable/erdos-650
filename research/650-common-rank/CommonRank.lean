import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace F3CommonRank

/-- Two exact equal-length progression rows in the same open interval
meet only at matching ordinal positions. The rows may have arbitrary real
steps and independent phases. -/
theorem shared_rank {L R a b d e : ℝ} {n i j : ℕ}
    (hd : 0 < d) (de : d < e) (hi : i < n) (hj : j < n)
    (haLeft : a - d ≤ L) (hbFirst : L < b)
    (haRight : R ≤ a + (n : ℝ)*d)
    (hbLast : b + ((n : ℝ)-1)*e < R)
    (hmeet : a + (i : ℝ)*d = b + (j : ℝ)*e) : i=j := by
  have hie : (i : ℝ) < n := by exact_mod_cast hi
  have hje : (j : ℝ) < n := by exact_mod_cast hj
  have he : 0 < e := hd.trans de
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 : (i : ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hjp : 0 < (j : ℝ) := by linarith [show 0 ≤ (i : ℝ) by positivity]
    have h2 : ((i : ℝ)+1)*d < (j : ℝ)*e :=
      (mul_le_mul_of_nonneg_right h1 hd.le).trans_lt (mul_lt_mul_of_pos_left de hjp)
    exfalso
    linarith
  · exact hij
  · have h1 : (j : ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hpos : 0 < (n : ℝ)-i := sub_pos.mpr hie
    have h2 : ((n : ℝ)-i)*d < ((n : ℝ)-1-j)*e :=
      (mul_lt_mul_of_pos_left de hpos).trans_le
        (mul_le_mul_of_nonneg_right (by linarith) he.le)
    exfalso
    linarith

/-- Three pair intersections close a linear cycle in ordinal rank space.
This is independent of the number of hits or normalization. -/
theorem three_rank_cycle {a b c d e f : ℝ} {i j k : ℕ}
    (hab : a + (i : ℝ)*d = b + (i : ℝ)*e)
    (hac : a + (j : ℝ)*d = c + (j : ℝ)*f)
    (hbc : b + (k : ℝ)*e = c + (k : ℝ)*f) :
    ((j : ℝ)-i)*(e-d)=((k : ℝ)-j)*(f-e) := by
  linarith

/-- The intersection of the shortest and longest rows lies strictly
between the other two intersections, after orienting their order. -/
theorem three_rank_order {a b c d e f : ℝ} {i j k : ℕ}
    (de : d < e) (ef : e < f) (hik : i < k)
    (hab : a + (i : ℝ)*d = b + (i : ℝ)*e)
    (hac : a + (j : ℝ)*d = c + (j : ℝ)*f)
    (hbc : b + (k : ℝ)*e = c + (k : ℝ)*f) :
    i < j ∧ j < k := by
  have h := three_rank_cycle hab hac hbc
  have hik' : (i : ℝ) < k := by exact_mod_cast hik
  constructor
  · by_contra hbad
    have hji : (j : ℝ) ≤ i := by exact_mod_cast (Nat.le_of_not_gt hbad)
    have hl : ((j : ℝ)-i)*(e-d)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hji) (sub_nonneg.mpr de.le)
    have hr : 0<((k : ℝ)-j)*(f-e) :=
      mul_pos (sub_pos.mpr (hji.trans_lt hik')) (sub_pos.mpr ef)
    linarith
  · by_contra hbad
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hbad)
    have hl : 0<((j : ℝ)-i)*(e-d) :=
      mul_pos (sub_pos.mpr (hik'.trans_le hkj)) (sub_pos.mpr de)
    have hr : ((k : ℝ)-j)*(f-e)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hkj) (sub_nonneg.mpr ef.le)
    linarith

/-- The oriented six-hit rank shapes are indexed by three distinct ranks:
there are exactly twenty possible triples before arithmetic elimination. -/
theorem six_rank_shape_count :
    ((Finset.univ : Finset (Fin 6)).powersetCard 3).card = 20 := by
  rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  decide

end F3CommonRank

#print axioms F3CommonRank.shared_rank
#print axioms F3CommonRank.three_rank_cycle
#print axioms F3CommonRank.three_rank_order
#print axioms F3CommonRank.six_rank_shape_count
