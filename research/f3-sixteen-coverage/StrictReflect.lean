import TreeSound

/-! Reflect a strict ranked Hall window before constructing the packet model. -/
set_option autoImplicit false
namespace PacketSixteen
open WindowBudget Finset

private def reflectStep (k N : ℤ) := -k-3*N
private def reflectCoord (x : ℕ → ℤ) (n i : ℕ) : ℤ :=
  if i < n then 3*x n-x (n-1-i) else x n

/-- Exact anchored reflection; unlike loose packet reflection, this rebuilds the rows. -/
theorem Ranked.reflectStrict {k : ℤ} {D A : Marks} {x : ℕ → ℤ} {n L H : ℕ}
    (h : Ranked k D A x n L H true) (hL : 2 ≤ L) :
    Ranked (reflectStep k (x n)) D (A.image Neg.neg) (reflectCoord x n)
      n (n-H+1) (n-L+1) true := by
  classical
  let y := reflectCoord x n
  let N := x n
  have yn : y n = N := if_neg (Nat.lt_irrefl n)
  have yy (i : ℕ) (hi : i<n) : y i = 3*N-x (n-1-i) := if_pos hi
  obtain ⟨lp,lh,hn⟩ := h.frame.sizes
  obtain ⟨e0,e1,en⟩ := h.frame.ends
  obtain ⟨anchorL,anchorH⟩ := h.frame.anchors rfl
  have xa : y (n-H+1-1) = N := by
    rw [yy _ (by omega), show n-1-(n-H+1-1)=H-1 by omega]
    omega
  have xb : y (n-L+1-1) = 2*N := by
    rw [yy _ (by omega), show n-1-(n-L+1-1)=L-1 by omega]
    omega
  have inc (i j : ℕ) (ij : i<j) (jn : j<n) : y i<y j := by
    rw [yy _ (by omega), yy _ jn]
    have z := h.frame.increasing (n-1-j) (n-1-i) (by omega) (by omega)
    omega
  have c : (A.image Neg.neg).card = A.card :=
    card_image_of_injective _ neg_injective
  change Ranked (reflectStep k N) D (A.image Neg.neg) y n (n-H+1) (n-L+1) true
  refine ⟨⟨⟨by omega,by omega,by omega⟩,inc,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [yn,yy 0 (by omega),yy (n-1) (by omega)]
    simp only [Nat.sub_zero, Nat.sub_self]
    dsimp [N]
    exact ⟨by omega,by omega,en⟩
  · rw [yn]
    refine ⟨xa.le,?_,xb.le,?_⟩
    · rw [← xa]; exact inc _ _ (by omega) (by omega)
    · rw [← xb]; exact inc _ _ (by omega) (by omega)
  · intro _
    rw [yn]; exact ⟨xa,xb⟩
  · rw [yn]
    refine ⟨h.data.bounds,?_,?_⟩
    · intro hd
      exact (h.removed rfl hd).elim
    · intro b hb z hd lo hi
      apply mem_image.mpr
      obtain ⟨w,hw⟩ := hd
      have hzDvd : b ∣ -z := ⟨-w, by rw [hw, mul_neg]⟩
      refine ⟨-z,h.data.covers b hb (-z) hzDvd ?_ ?_,neg_neg z⟩
      all_goals unfold reflectStep at lo hi; omega
  · rw [c]; exact h.labels
  · rw [c]; exact h.marks
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨i,il,ix⟩ := h.rank u hu
    refine ⟨n-1-i,by omega,?_⟩
    rw [yy _ (by omega),show n-1-(n-1-i)=i by omega,ix]
    unfold reflectStep
    dsimp [N]
    omega
  · rw [yn]
    exact h.removed

/-- A certified strict donor closes the reflected ranked profile. -/
theorem Ranked.closeViaStrictMirror {k : ℤ} {D A : Marks} {x : ℕ → ℤ}
    {n L H : ℕ} (h : Ranked k D A x n L H true) (hL : 2 ≤ L) (sz : D.card = n)
    (donor : ∀ (y : ℕ → ℤ) (S : Family),
      Model y n (n-H+1) (n-L+1) true S → Search n (n-H+1) (n-L+1) true n S → False) :
    False := by
  obtain ⟨S,c,m⟩ := (h.reflectStrict hL).model
  rw [sz] at c
  exact donor _ S m
    ⟨c,m.candidate.uniqueL,m.candidate.uniqueR,m.candidate.shape,fun _ _ _ _ _ _ a b =>
       (m.candidate.order _ _ _ (.inl a) _ _ _ (.inl b)).1⟩

/-- If either reflected key count is too small, no tree is needed. -/
theorem Ranked.closeViaStrictCount {k : ℤ} {D A : Marks} {x : ℕ → ℤ}
    {n L H : ℕ} (h : Ranked k D A x n L H true) (hL : 2 ≤ L) (sz : D.card = n)
    (small : (n-H+1) * ((n-L+1)-(n-H+1)-1) < n ∨
      ((n-L+1)-(n-H+1)) * (n-(n-L+1)) < n) : False :=
  h.closeViaStrictMirror hL sz (fun _ _ _ sr =>
    small.elim (fun a => absurd (KernelTree.search_le_left sr) (not_le_of_gt a))
      (fun a => absurd (KernelTree.search_le_right sr) (not_le_of_gt a)))

/-- The strict case with cut pair (3,10) needs no tree at 15 marks. -/
theorem strict_15_3_10_no_tree {k : ℤ} {D A : Marks} {x : ℕ → ℤ}
    (h : Ranked k D A x 15 3 10 true) (sz : D.card=15) : False :=
  h.closeViaStrictCount (by decide) sz (Or.inr (by decide))

end PacketSixteen
#print axioms PacketSixteen.Ranked.reflectStrict
#print axioms PacketSixteen.strict_15_3_10_no_tree
#print axioms PacketSixteen.Ranked.closeViaStrictMirror
#print axioms PacketSixteen.Ranked.closeViaStrictCount
