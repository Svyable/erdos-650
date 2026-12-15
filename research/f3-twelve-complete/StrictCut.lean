import Regular
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

namespace Erdos650Twelve

/-- Strictly positive distances on the two sides of c. When the gap
divides the cut, replace the zero distance using a guaranteed vacancy. -/
def slot (c N a : ℤ) : ℤ × ℤ :=
  if c%a = 0 then
    if 2*a<N then
      if c%(3*a)=a then (2*a,a) else (a,2*a)
    else (a,a)
  else (c%a,a-c%a)

theorem anchor_shape {a c N : ℤ} (hz : c%a=0) :
    slot c N a = (a,a) ∧ N≤2*a ∨
    slot c N a = (a,2*a) ∧ c%(3*a)≠a ∨
    slot c N a = (2*a,a) ∧ c%(3*a)=a := by
  unfold slot
  rw [if_pos hz]
  split_ifs <;> simp_all

/-- The only ordinary label that can collide with an asymmetric
replacement has size 3a. The remainder test excludes exactly its cell. -/
theorem anchor_separate {a b c N : ℤ} (ha : 0<a) (hb : b<N)
    (hz : c%a=0) (hn : c%b≠0) (he : slot c N a=slot c N b) : False := by
  have ht : slot c N b = (c%b,b-c%b) := if_neg hn
  rw [ht] at he
  rcases anchor_shape (N:=N) hz with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
  · rw [h,Prod.mk.injEq] at he
    omega
  · rw [h,Prod.mk.injEq] at he
    have h3 : b=3*a := by omega
    rw [h3] at he
    omega
  · rw [h,Prod.mk.injEq] at he
    have h3 : b=3*a := by omega
    rw [h3] at he
    omega

theorem slot_injective {a b c N : ℤ} (ha : 0<a ∧ a<N) (hb : 0<b ∧ b<N)
    (he : slot c N a=slot c N b) : a=b := by
  by_cases hza : c%a=0
  · by_cases hzb : c%b=0
    · rcases anchor_shape (N:=N) hza with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;>
        rcases anchor_shape (N:=N) hzb with ⟨g,_⟩|⟨g,_⟩|⟨g,_⟩ <;>
        rw [h,g,Prod.mk.injEq] at he <;> omega
    · exact False.elim (anchor_separate ha.1 hb.2 hza hzb he)
  by_cases hzb : c%b=0
  · exact False.elim (anchor_separate hb.1 ha.2 hzb hza he.symm)
  unfold slot at he
  rw [if_neg hza,if_neg hzb,Prod.mk.injEq] at he
  omega

theorem slot_valid {a c N : ℤ} (ha : 0<a ∧ a<N) :
    let s := slot c N a
    (0<s.1 ∧ s.1<N ∧ 0<s.2 ∧ s.2<N) ∧ a ∣ c-s.1 ∧ a ∣ c+s.2 := by
  have hd : a ∣ c - c%a := ⟨c/a,by have h := Int.emod_add_mul_ediv c a; omega⟩
  by_cases hz : c%a=0
  · rw [hz,sub_zero] at hd
    have h2 : a ∣ 2*a := Int.dvd_mul_left 2 a
    have h1 : a ∣ a := dvd_refl _
    simp only [slot,if_pos hz]
    split_ifs <;> exact ⟨by dsimp; omega,Int.dvd_sub hd (by first | exact h1 | exact h2),
      Int.dvd_add hd (by first | exact h1 | exact h2)⟩
  · have h0 := Int.emod_nonneg c (by omega : a≠0)
    have h1 := Int.emod_lt_of_pos c ha.1
    simp only [slot,if_neg hz]
    have hsum : a ∣ c+(a-c%a) := by
      rw [show c+(a-c%a)=c-c%a+a by omega]
      exact Int.dvd_add hd (dvd_refl _)
    exact ⟨by omega,hd,hsum⟩

def beforeCut (G : Finset ℤ) (c N : ℤ) := G.filter fun w => c-N<w ∧ w<c
def afterCut (G : Finset ℤ) (c N : ℤ) := G.filter fun t => c<t ∧ t<c+N

/-- Every label smaller than N injects into the product of the two
open sides, even if many labels divide c. -/
theorem strict_cut {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N)
    (c : ℤ) (hc : k+N≤c ∧ c≤k+2*N) :
    (S.erase N).card ≤ (beforeCut G c N).card * (afterCut G c N).card := by
  classical
  have valid : ∀ a ∈ S.erase N, 0<a ∧ a<N := by
    intro a ha
    obtain ⟨hne,has⟩ := Finset.mem_erase.mp ha
    have := h.labels a has
    omega
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a => (c-(slot c N a).1,c+(slot c N a).2))
  · intro a ha
    obtain ⟨hs,hd,he⟩ := slot_valid (c:=c) (valid a ha)
    have hm := h.multiples a (Finset.mem_of_mem_erase ha)
    change (c-(slot c N a).1,c+(slot c N a).2) ∈ beforeCut G c N ×ˢ afterCut G c N
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hm (c-(slot c N a).1) (by omega) (by omega) hd,by omega,by omega⟩,
       Finset.mem_filter.mpr ⟨hm (c+(slot c N a).2) (by omega) (by omega) he,by omega,by omega⟩⟩
  · intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only at h1 h2
    exact slot_injective (c:=c) (valid a ha) (valid b hb) (Prod.ext (by omega) (by omega))

#print axioms anchor_shape
#print axioms anchor_separate
#print axioms slot_injective
#print axioms slot_valid
#print axioms strict_cut
end Erdos650Twelve
