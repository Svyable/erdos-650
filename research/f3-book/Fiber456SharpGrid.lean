import F3Book.Fiber456SharpSearch

namespace F3Book.Sharp456
open Finset

noncomputable def rowChoice (F : Finset ℕ) (i : ℕ) : Fin 7 :=
  if h : ∃ c∈F, c/6=i then ⟨(Classical.choose h)%6,by omega⟩ else 6

theorem rowChoice_mem {F : Finset ℕ} {i : ℕ} (h : (rowChoice F i).val < 6) :
    i*6+(rowChoice F i).val ∈ F := by
  by_cases hs : ∃ c∈F, c/6=i
  · obtain ⟨hc,hr⟩ := Classical.choose_spec hs
    simp only [rowChoice,dif_pos hs]
    change i*6+(Classical.choose hs)%6 ∈ F
    rw [show i*6+(Classical.choose hs)%6 = Classical.choose hs by omega]
    exact hc
  · simp [rowChoice,hs] at h

theorem rowChoice_eq {F : Finset ℕ} (hu : ∀ c∈F, ∀ d∈F, c/6=d/6 → c=d)
    {c : ℕ} (hc : c∈F) : (rowChoice F (c/6)).val = c%6 := by
  unfold rowChoice
  split
  · rename_i h
    obtain ⟨ha,hr⟩ := Classical.choose_spec h
    change (Classical.choose h)%6=c%6
    rw [hu _ ha c hc hr]
  · rename_i h
    exact (h ⟨c,hc,rfl⟩).elim

theorem mem_chosen (a b c d : Fin 7) (k : ℕ) :
    k ∈ chosen a b c d ↔ (a.val<6 ∧ k=a.val) ∨ (b.val<6 ∧ k=6+b.val) ∨
      (c.val<6 ∧ k=12+c.val) ∨ (d.val<6 ∧ k=18+d.val) := by
  unfold chosen
  split_ifs <;> simp_all [List.mem_append] <;> tauto

noncomputable def pickGroup (F : Finset ℕ) : List ℕ :=
  chosen (rowChoice F 0) (rowChoice F 1) (rowChoice F 2) (rowChoice F 3)

theorem pickGroup_mem {F : Finset ℕ} (hb : ∀ c∈F, c<24)
    (hu : ∀ c∈F, ∀ d∈F, c/6=d/6 → c=d) (k : ℕ) :
    k∈pickGroup F ↔ k∈F := by
  unfold pickGroup
  rw [mem_chosen]
  constructor
  · intro h
    rcases h with h | h | h | h
    · rw [h.2]
      simpa using rowChoice_mem h.1
    · rw [h.2]
      simpa using rowChoice_mem h.1
    · rw [h.2]
      simpa using rowChoice_mem h.1
    · rw [h.2]
      simpa using rowChoice_mem h.1
  · intro hk
    have h := rowChoice_eq hu hk
    have hb' := hb k hk
    have hr : k/6<4 := by omega
    have hr' : k/6=0 ∨ k/6=1 ∨ k/6=2 ∨ k/6=3 := by omega
    rcases hr' with hh | hh | hh | hh
    · rw [hh] at h
      exact Or.inl ⟨by omega,by omega⟩
    · rw [hh] at h
      exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · rw [hh] at h
      exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    · rw [hh] at h
      exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

theorem chosen_nodup : ∀ a b c d : Fin 7, (chosen a b c d).Nodup := by
  decide +kernel

theorem pickGroup_nodup (F : Finset ℕ) : (pickGroup F).Nodup :=
  chosen_nodup _ _ _ _

theorem pickGroup_catalogue {F : Finset ℕ} (hn : F.Nonempty)
    (hb : ∀ c∈F, c<24) (hu : ∀ c∈F, ∀ d∈F, c/6=d/6 → c=d)
    (ha : ∀ c∈F, ∀ d∈F, c<d → c/6<d/6 ∧ d%6<c%6) :
    ∃ i : Fin 209, group i.val = pickGroup F := by
  obtain ⟨c,hc⟩ := hn
  have hcm := (pickGroup_mem hb hu c).mpr hc
  have hne : 0 < (pickGroup F).length := List.length_pos_of_mem hcm
  have hv : antichain (pickGroup F) := fun c hc d hd h =>
    ha c ((pickGroup_mem hb hu c).mp hc) d ((pickGroup_mem hb hu d).mp hd) h
  exact catalogue_covers _ _ _ _ hne hv

private theorem pairwise_mem_imp {l : List ℕ} {P Q : ℕ→ℕ→Prop} (h : l.Pairwise P)
    (imp : ∀ a∈l, ∀ b∈l, P a b → Q a b) : l.Pairwise Q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h ⊢
    exact ⟨fun b hb => imp a (by simp) b (List.mem_cons_of_mem _ hb) (h.1 b hb),
      ih h.2 (fun x hx y hy => imp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩

/-- Abstract grid adapter: actual selected cells partition by their sum labels.
Every group is a catalogue antichain; canonical size order has no mathematical
effect on the chosen cells. -/
theorem grid_456_upper (closed : search 5 0 [] 0 = false) {F : Finset ℕ} {g : Row}
    (positive : ∀ i, 0 < g i) (hb : ∀ c∈F, c<24)
    (hAnti : ∀ c∈F, ∀ d∈F, c<d → ev g (sumRow c)=ev g (sumRow d) →
      c/6<d/6 ∧ d%6<c%6)
    (hDiff : ∀ c∈F, ∀ d∈F, ev g (diffRow c)=ev g (diffRow d) → c=d)
    (hSum : (F.image (fun c => ev g (sumRow c))).card ≤ 5) : F.card ≤ 13 := by
  classical
  by_contra hn
  let f := fun c => ev g (sumRow c)
  let V := F.image f
  let pool := fun v => F.filter fun c => f c=v
  have pMem : ∀ v c, c∈pool v ↔ c∈F ∧ f c=v := fun _ _ => mem_filter
  have pn : ∀ v∈V, (pool v).Nonempty := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact ⟨c,(pMem _ _).mpr ⟨hc,rfl⟩⟩
  have pb : ∀ v c, c∈pool v → c<24 := fun v c hc => hb c ((pMem v c).mp hc).1
  have pa : ∀ v c, c∈pool v → ∀ d, d∈pool v → c<d → c/6<d/6 ∧ d%6<c%6 := by
    intro v c hc d hd hlt
    obtain ⟨hc,hc'⟩ := (pMem v c).mp hc
    obtain ⟨hd,hd'⟩ := (pMem v d).mp hd
    exact hAnti c hc d hd hlt (hc'.trans hd'.symm)
  have pu : ∀ v c, c∈pool v → ∀ d, d∈pool v → c/6=d/6 → c=d := by
    intro v c hc d hd h
    rcases lt_trichotomy c d with hlt | he | hlt
    · have := (pa v c hc d hd hlt).1
      omega
    · exact he
    · have := (pa v d hd c hc hlt).1
      omega
  have cat : ∀ v∈V, ∃ i : Fin 209, group i.val = pickGroup (pool v) := by
    intro v hv
    exact pickGroup_catalogue (pn v hv) (pb v) (pu v) (pa v)
  let id : ℤ → ℕ := fun v => if hv : v∈V then (Classical.choose (cat v hv)).val else 0
  have id_lt : ∀ v∈V, id v<209 := by
    intro v hv
    simp only [id,dif_pos hv]
    exact (Classical.choose (cat v hv)).isLt
  have id_eq : ∀ v∈V, group (id v) = pickGroup (pool v) := by
    intro v hv
    simp only [id,dif_pos hv]
    exact Classical.choose_spec (cat v hv)
  have idMem : ∀ v∈V, ∀ c, c∈group (id v) ↔ c∈pool v := by
    intro v hv c
    rw [id_eq v hv,pickGroup_mem (pb v) (pu v)]
  have idInj : Set.InjOn id V := by
    intro v hv w hw he
    have hv' := mem_coe.mp hv
    have hw' := mem_coe.mp hw
    obtain ⟨c,hc⟩ := pn v hv'
    have hm := (idMem v hv' c).mpr hc
    rw [he] at hm
    have hc' := (idMem w hw' c).mp hm
    exact ((pMem v c).mp hc).2.symm.trans ((pMem w c).mp hc').2
  let P := (V.image id).sort (·≤·)
  have memP : ∀ i, i∈P ↔ ∃ v∈V, id v=i := by
    intro i
    simp [P]
  have Psort : P.Pairwise (·<·) := (V.image id).sortedLT_sort
  have Pnodup : P.Nodup := (V.image id).sort_nodup _
  have Plen : P.length ≤ 5 := by
    simp only [P,Finset.length_sort,Finset.card_image_of_injOn idInj]
    exact hSum
  have Pbound : ∀ i∈P, 0≤i ∧ i<209 := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := (memP i).mp hi
    exact ⟨Nat.zero_le _,id_lt v hv⟩
  have groupSpec : ∀ i∈P, ∃ v∈V, ∀ c, c∈group i ↔ c∈pool v := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := (memP i).mp hi
    exact ⟨v,hv,idMem v hv⟩
  have groupNonempty : ∀ i∈P, group i ≠ [] := by
    intro i hi
    obtain ⟨v,hv,hg⟩ := groupSpec i hi
    obtain ⟨c,hc⟩ := pn v hv
    have hm := (hg c).mpr hc
    intro he
    rw [he] at hm
    simpa using hm
  have headMem : ∀ i∈P, (group i).headD 0 ∈ group i := by
    intro i hi
    cases he : group i with
    | nil => exact (groupNonempty i hi he).elim
    | cons c cs => simp [he]
  have hdP : ∀ i∈P, (group i).Nodup := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := (memP i).mp hi
    rw [id_eq v hv]
    exact pickGroup_nodup _
  have disj : ∀ i∈P, ∀ j∈P, i≠j → List.Disjoint (group i) (group j) := by
    intro i hi j hj hne c hc hc'
    obtain ⟨v,hv,rfl⟩ := (memP i).mp hi
    obtain ⟨w,hw,rfl⟩ := (memP j).mp hj
    have a := ((pMem _ _).mp ((idMem v hv c).mp hc)).2
    have b := ((pMem _ _).mp ((idMem w hw c).mp hc')).2
    exact hne (congrArg id (a.symm.trans b))
  have cellsEq : ∀ c, c∈cells (groups P) ↔ c∈F := by
    intro c
    change c∈P.flatMap group ↔ c∈F
    constructor
    · intro hc
      obtain ⟨i,hi,hc'⟩ := List.mem_flatMap.mp hc
      obtain ⟨v,hv,hh⟩ := groupSpec i hi
      exact ((pMem v c).mp ((hh c).mp hc')).1
    · intro hc
      have hv : f c ∈ V := mem_image_of_mem f hc
      exact List.mem_flatMap.mpr ⟨id (f c),(memP _).mpr ⟨f c,hv,rfl⟩,
        (idMem _ hv c).mpr ((pMem _ _).mpr ⟨hc,rfl⟩)⟩
  have cellNodup : (cells (groups P)).Nodup := by
    change (P.flatMap group).Nodup
    exact List.nodup_flatMap.mpr ⟨hdP,pairwise_mem_imp Psort
      (fun i hi j hj hlt => disj i hi j hj (ne_of_lt hlt))⟩
  have repNodup : (reps (groups P)).Nodup := by
    change (P.map (fun i => (group i).headD 0)).Nodup
    apply Pnodup.map_on
    intro i hi j hj h
    by_contra hne
    exact disj i hi j hj hne (headMem i hi) (h.symm ▸ headMem j hj)
  have valid : Valid g (groups P) := by
    refine ⟨positive,?_,cellNodup,?_,repNodup,?_⟩
    · intro G hG c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hG
      obtain ⟨v,hv,hg⟩ := groupSpec i hi
      exact ((pMem _ _).mp ((hg c).mp hc)).2.trans
        (((pMem _ _).mp ((hg _).mp (headMem i hi))).2.symm)
    · intro c hc d hd he
      exact hDiff c ((cellsEq c).mp hc) d ((cellsEq d).mp hd) he
    · intro c hc d hd he
      change c∈P.map (fun i => (group i).headD 0) at hc
      change d∈P.map (fun i => (group i).headD 0) at hd
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
      obtain ⟨v,hv,rfl⟩ := (memP i).mp hi
      obtain ⟨w,hw,rfl⟩ := (memP j).mp hj
      have a := ((pMem _ _).mp ((idMem v hv _).mp (headMem _ hi))).2
      have b := ((pMem _ _).mp ((idMem w hw _).mp (headMem _ hj))).2
      have eq : v=w := a.symm.trans (he.trans b)
      rw [eq]
  have eqF : (cells (groups P)).toFinset = F := by
    ext c
    simpa using cellsEq c
  have hcard := congrArg Finset.card eqF
  rw [List.toFinset_card_of_nodup cellNodup] at hcard
  have hc : count P = F.card := by
    simpa [cells,groups,count,List.length_flatten,List.map_map,Function.comp_def] using hcard
  have ht : 14 ≤ 0+count P := by omega
  have go := search_complete 5 0 [] P 0 (by simpa using valid) Plen Pbound Psort (by rfl) ht
  rw [closed] at go
  contradiction

#print axioms grid_456_upper
end F3Book.Sharp456
