import PacketClosure

/-! A rank-only cut test. Reversing the order of the two inner centers
forces a span strictly longer than N. Neither cut edge of ANY third block
may contain that span. -/
set_option autoImplicit false
namespace PacketRanks
variable {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {S : Family}

def Dominance (S : Family) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, q.v ≤ p.u →
    ¬ ((r.i ≤ q.s ∧ p.t ≤ r.u) ∨ (r.v ≤ q.s ∧ p.t ≤ r.j))

theorem Model.long_span (h : Model x n L H s S)
    {p q : Block} (hp : p ∈ S) (hq : q ∈ S) (ord : q.v ≤ p.u) :
    x n < x p.t - x q.s := by
  have f := h.frame
  obtain ⟨_,lh,hn⟩ := f.sizes
  obtain ⟨l,_,_,u⟩ := f.cuts
  obtain ⟨_,pp⟩ := h.blocks p hp
  obtain ⟨_,qq⟩ := h.blocks q hq
  obtain ⟨pi,_,pu,pv,_,_,_,_⟩ := pp.shape
  obtain ⟨_,_,_,_,qj,qr,_,_⟩ := qq.shape
  have left := f.le (i:=p.i) (j:=L-1) (by omega) (by omega)
  have right := f.le qj qr
  have mid := f.le ord (by omega)
  obtain ⟨_,_,_,_⟩ := pp.ap
  obtain ⟨_,_,_,_⟩ := qq.ap
  omega

theorem Model.dominance (h : Model x n L H s S) : Dominance S := by
  intro p hp q hq r hr ord bad
  have big := h.long_span hp hq ord
  obtain ⟨lt,mid,hi,_⟩ := h.ap (i:=q.s) (t:=q.v) (j:=q.j)
    (.inl ⟨q,hq,.inr ⟨rfl,rfl,rfl⟩⟩)
  have qs : q.s < n := by omega
  obtain ⟨_,rr⟩ := h.blocks r hr
  obtain ⟨_,_,uv,vh,hj,jr,_,_⟩ := rr.shape
  obtain ⟨_,_,_,_⟩ := rr.ap
  have := rr.step.2.1
  rcases bad with ⟨l,u⟩|⟨l,u⟩
  · have := h.frame.le l qs
    have := h.frame.le u (by omega)
    omega
  · have := h.frame.le l qs
    have := h.frame.le u jr
    omega

/-- A double progression using the two anchors has step N/2.
No first triple can span the resulting two steps on its right. -/
def AnchorCut (L H : ℕ) (s : Bool) (S : Family) : Prop :=
  s = true → ∀ p ∈ S, ∀ q ∈ S, p.i = L-1 → p.v = H-1 →
    p.t = p.v → p.s = p.u → q.u ≤ p.u → p.j ≤ q.t → False

theorem Model.anchorCut (h : Model x n L H s S) : AnchorCut L H s S := by
  intro st p hp q hq pi pv pt ps qu pj
  obtain ⟨i,v⟩ := h.frame.anchors st
  rw [←pi] at i
  rw [←pv] at v
  obtain ⟨_,pp⟩ := h.blocks p hp
  obtain ⟨_,qq⟩ := h.blocks q hq
  obtain ⟨_,_,_,_,_,_,_,_⟩ := pp.shape
  obtain ⟨_,_,_,_⟩ := pp.ap
  obtain ⟨_,_,_,_⟩ := qq.ap
  have := qq.step.2.2 st
  have := h.frame.le qu (by omega)
  have := h.frame.le pj (h.ap (i:=q.i) (t:=q.u) (j:=q.t)
    (.inl ⟨q,hq,.inl ⟨rfl,rfl,rfl⟩⟩)).2.2.1
  omega

end PacketRanks
#print axioms PacketRanks.Model.anchorCut
#print axioms PacketRanks.Model.long_span
#print axioms PacketRanks.Model.dominance
