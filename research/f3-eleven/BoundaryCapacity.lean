module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.ByContra
public import Lean

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

@[expose] public section

namespace Erdos650Eleven

/-- At an aligned interval endpoint, the first-cut boundary row injects
backwards into the left window. Equality in its product capacity would
force two crossed edges of the same gap. -/
theorem boundary_capacity
    (E : Finset (Nat × Nat)) (L M : Finset Nat) (p q : Nat)
    (hp : p ∈ L) (hq : q ∈ M)
    (hsub : E ⊆ L ×ˢ M)
    (hcolumn : ∀ w : Nat, (w,q) ∈ E → w=p)
    (hrow : ∀ t : Nat, (p,t) ∈ E → t≠q →
      t≤2*p ∧ 2*p-t ∈ L.erase p)
    (hgap : ∀ e ∈ E, ∀ f ∈ E,
      e.2-e.1=f.2-f.1 → e=f) :
    E.card ≤ (L.card-1)*(M.card-1)+L.card ∧
      (3≤L.card → E.card < (L.card-1)*(M.card-1)+L.card) := by
  classical
  let C : Finset (Nat × Nat) :=
    (L.erase p ×ˢ M.erase q) ∪ ({p} ×ˢ L)
  let encode : Nat × Nat → Nat × Nat := fun z =>
    if z.1=p then (p, if z.2=q then p else 2*p-z.2) else z
  have enc_first (z : Nat × Nat) : (encode z).1=z.1 := by
    by_cases h : z.1=p <;> simp [encode,h]
  have enc_mem : ∀ z ∈ E, encode z ∈ C := by
    rintro ⟨w,t⟩ hz
    obtain ⟨hwL,htM⟩ := Finset.mem_product.mp (hsub hz)
    by_cases hw : w=p
    · subst w
      have hc : (p,if t=q then p else 2*p-t) ∈ C := by
        apply Finset.mem_union_right
        refine Finset.mem_product.mpr ⟨by simp, ?_⟩
        by_cases ht : t=q
        · simpa [ht] using hp
        · simpa [ht] using (Finset.mem_erase.mp (hrow t hz ht).2).2
      simpa [encode] using hc
    · have ht : t≠q := by
        intro he
        subst t
        exact hw (hcolumn w hz)
      have hc : (w,t) ∈ C := by
        apply Finset.mem_union_left
        exact Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hw,hwL⟩,Finset.mem_erase.mpr ⟨ht,htM⟩⟩
      simpa [encode,hw] using hc
  have enc_inj : Set.InjOn encode (↑E : Set (Nat × Nat)) := by
    rintro ⟨w,t⟩ hz ⟨w',t'⟩ hz' he
    have hww : w=w' := by
      calc
        w = (encode (w,t)).1 := (enc_first (w,t)).symm
        _ = (encode (w',t')).1 := congrArg Prod.fst he
        _ = w' := enc_first (w',t')
    subst w'
    by_cases hw : w=p
    · subst w
      by_cases ht : t=q
      · by_cases ht' : t'=q
        · subst t
          subst t'
          rfl
        · have hn : 2*p-t'≠p := (Finset.mem_erase.mp (hrow t' hz' ht').2).1
          apply False.elim
          apply hn
          simpa [encode,ht,ht'] using (congrArg Prod.snd he).symm
      · by_cases ht' : t'=q
        · have hn : 2*p-t≠p := (Finset.mem_erase.mp (hrow t hz ht).2).1
          apply False.elim
          apply hn
          simpa [encode,ht,ht'] using congrArg Prod.snd he
        · have heq : 2*p-t=2*p-t' := by
            simpa [encode,ht,ht'] using congrArg Prod.snd he
          have htb := (hrow t hz ht).1
          have ht'b := (hrow t' hz' ht').1
          have htt : t=t' := by omega
          subst t'
          rfl
    · simpa [encode,hw] using he
  have hdisj : Disjoint (L.erase p ×ˢ M.erase q) ({p} ×ˢ L) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    have hn := (Finset.mem_erase.mp (Finset.mem_product.mp hz).1).1
    have he : z.1=p := by
      simpa only [Finset.mem_singleton] using (Finset.mem_product.mp hz').1
    exact hn he
  have hL : (L.erase p).card=L.card-1 := by
    have h := Finset.card_erase_add_one hp
    omega
  have hM : (M.erase q).card=M.card-1 := by
    have h := Finset.card_erase_add_one hq
    omega
  have hC : C.card=(L.card-1)*(M.card-1)+L.card := by
    simp only [C,Finset.card_union_of_disjoint hdisj,Finset.card_product,
      Finset.card_singleton,Nat.one_mul,hL,hM]
  have hleC : E.card≤C.card :=
    Finset.card_le_card_of_injOn encode enc_mem enc_inj
  refine ⟨by omega,?_⟩
  intro hlarge
  by_contra! hnot
  have hecard : E.card=C.card := by omega
  have himagecard : (E.image encode).card=E.card :=
    Finset.card_image_iff.mpr enc_inj
  have himage : E.image encode=C := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
      exact enc_mem e he
    · omega
  have off_complete (w t : Nat)
      (hw : w∈L.erase p) (ht : t∈M.erase q) : (w,t)∈E := by
    have hc : (w,t)∈C :=
      Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hw,ht⟩)
    have hi : (w,t)∈E.image encode := by rw [himage]; exact hc
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hi
    have hwz : z.1=w := by
      calc
        z.1=(encode z).1 := (enc_first z).symm
        _=w := congrArg Prod.fst he
    have hn : z.1≠p := by
      rw [hwz]
      exact (Finset.mem_erase.mp hw).1
    have hzpair : z=(w,t) := by simpa [encode,hn] using he
    rwa [← hzpair]
  have row_complete (u : Nat) (hu : u∈L.erase p) :
      ∃ t∈M.erase q, t+u=2*p := by
    have huL := (Finset.mem_erase.mp hu).2
    have hc : (p,u)∈C :=
      Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by simp,huL⟩)
    have hi : (p,u)∈E.image encode := by rw [himage]; exact hc
    obtain ⟨⟨w,t⟩,hwt,he⟩ := Finset.mem_image.mp hi
    have hw : w=p := by
      calc
        w=(encode (w,t)).1 := (enc_first (w,t)).symm
        _=p := congrArg Prod.fst he
    subst w
    have ht : t≠q := by
      intro ht
      have he' : p=u := by simpa [encode,ht] using congrArg Prod.snd he
      exact (Finset.mem_erase.mp hu).1 he'.symm
    have he' : 2*p-t=u := by simpa [encode,ht] using congrArg Prod.snd he
    have hbound := (hrow t hwt ht).1
    refine ⟨t,Finset.mem_erase.mpr
      ⟨ht,(Finset.mem_product.mp (hsub hwt)).2⟩,?_⟩
    omega
  have hex : ∃ u∈L.erase p, ∃ v∈L.erase p, u≠v := by
    by_contra! hn
    have hc : (L.erase p).card≤1 := Finset.card_le_one.mpr (by
      intro u hu v hv
      exact hn u hu v hv)
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := hex
  obtain ⟨tu,htu,heu⟩ := row_complete u hu
  obtain ⟨tv,htv,hev⟩ := row_complete v hv
  have he₁ := off_complete v tu hv htu
  have he₂ := off_complete u tv hu htv
  have hsame : tu-v=tv-u := by omega
  have heq := hgap (v,tu) he₁ (u,tv) he₂ hsame
  have hvu : v=u := congrArg Prod.fst heq
  exact huv hvu.symm

#print axioms boundary_capacity

end Erdos650Eleven
