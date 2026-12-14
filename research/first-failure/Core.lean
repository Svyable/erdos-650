import Std
namespace FirstFailure
variable {ι α : Type} [DecidableEq ι] [DecidableEq α]
def Covers (R : ι → α → Prop) (S : List ι) (V : List α) :=
  ∀ i ∈ S, ∀ x, R i x → x ∈ V

private theorem thin (v : List α) :
    ∃ w : List α, w.Nodup ∧ w.length ≤ v.length ∧ v ⊆ w := by
  induction v with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨w,hw,le,sub⟩ := ih
    by_cases h : x ∈ w
    · exact ⟨w,hw,by simp only [List.length_cons]; omega,
        List.cons_subset.mpr ⟨h,sub⟩⟩
    · exact ⟨x::w,List.nodup_cons.mpr ⟨h,hw⟩,Nat.succ_le_succ le,
        List.cons_subset_cons _ sub⟩

-- Minimize labels among deficient covers, allowing arbitrary surplus marks.
theorem core (R : ι → α → Prop) (S : List ι) (V : List α)
    (nd : S.Nodup) (cov : Covers R S V) (bad : V.length < S.length) :
    ∃ U : List ι, ∃ W : List α, U ⊆ S ∧ U.Nodup ∧ W.Nodup ∧ Covers R U W ∧
      W.length + 1 = U.length ∧
      (∀ T : List ι, T ⊆ U → T.Nodup → T.length < U.length →
        ∀ B : List α, Covers R T B → T.length ≤ B.length) ∧
      ∀ x ∈ W, ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ R i x ∧ R j x := by
  classical
  induction S using (measure (fun s : List ι => s.length)).wf.induction generalizing V with
  | h S ih =>
    by_cases short : ∃ T : List ι, T ⊆ S ∧ T.Nodup ∧ T.length < S.length ∧
        ∃ B : List α, Covers R T B ∧ B.length < T.length
    · obtain ⟨T,ts,tn,lt,B,bc,bl⟩ := short
      obtain ⟨U,W,ut,h⟩ := ih T lt B tn bc bl
      exact ⟨U,W,List.Subset.trans ut ts,h⟩
    have small (T : List ι) (ts : T ⊆ S) (tn : T.Nodup) (lt : T.length < S.length)
        (B : List α) (bc : Covers R T B) : T.length ≤ B.length :=
      Nat.le_of_not_gt fun h => short ⟨T,ts,tn,lt,B,bc,h⟩
    have rem (i : ι) (hi : i ∈ S) (B : List α) (bc : Covers R (S.erase i) B) :
        S.length - 1 ≤ B.length := by
      have eq := List.length_erase_of_mem hi
      rw [← eq]
      exact small _ List.erase_subset (nd.erase _) (by omega) _ bc
    obtain ⟨i,hi⟩ : ∃ i, i ∈ S := by
      cases S with
      | nil => simp at bad
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨W,wn,wl,sub⟩ := thin V
    have wc : Covers R S W := fun j hj x hx => sub (cov j hj x hx)
    have h := rem i hi W (fun j hj => wc j (List.mem_of_mem_erase hj))
    refine ⟨S,W,List.Subset.refl _,nd,wn,wc,by omega,small,?_⟩
    intro x hx
    have survive (a : ι) (ha : a ∈ S) : ∃ b ∈ S, a ≠ b ∧ R b x := by
      apply Classical.byContradiction
      intro no
      have c : Covers R (S.erase a) (W.erase x) := by
        intro b hb y hy
        have bs := List.mem_of_mem_erase hb
        have ne : a ≠ b := by
          intro e
          subst b
          exact (nd.not_mem_erase) hb
        have yx : y ≠ x := by
          intro e
          subst y
          exact no ⟨b,bs,ne,hy⟩
        exact (List.mem_erase_of_ne yx).mpr (wc b bs y hy)
      have h' := rem a ha _ c
      rw [List.length_erase_of_mem hx] at h'
      have : 0 < W.length := List.length_pos_of_mem hx
      omega
    obtain ⟨b,hb,_,xb⟩ := survive i hi
    obtain ⟨c,hc,ne,xc⟩ := survive b hb
    exact ⟨b,hb,c,hc,ne,xb,xc⟩
#print axioms core
end FirstFailure
