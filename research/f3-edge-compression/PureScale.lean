import Midpoints

/-! The sharp scale for a seventeen-step obstruction with three marks per step.
The progression phases are independent, exactly as in the gap test. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace ThreeEdge

/-- The three consecutive marks are all the points of this phase in (0,3N).
Both exits allow equality because the window is open. -/
def Pure17 (N : ℤ) : Prop :=
  ∃ (x : Fin 16 → ℤ) (d : Fin 17 → ℤ), Function.Injective x ∧
    (∀ i, 0 < x i ∧ x i < 3*N) ∧ Function.Injective d ∧
    ∀ k, 0 < d k ∧ d k ≤ N ∧
      ∃ a b c, x a ≤ d k ∧ x b = x a + d k ∧ x c = x b + d k ∧ 3*N ≤ x c + d k

theorem pure_lower {N : ℤ} (h : Pure17 N) : 64 ≤ N := by
  obtain ⟨x,d,_,_,inj,steps⟩ := h
  by_contra! small
  have dist (k : Fin 17) : 0 ≤ N - d k ∧ N - d k < 16 := by
    obtain ⟨_,le,a,b,c,u,v,w,t⟩ := steps k
    omega
  let f : Fin 17 → Fin 16 := fun k => ⟨(N - d k).toNat,by have := dist k; omega⟩
  have fi : Function.Injective f := by
    intro i j e
    have eq : (N - d i).toNat = (N - d j).toNat := congrArg Fin.val e
    have := dist i
    have := dist j
    exact inj (by omega)
  have := Fintype.card_le_of_injective f fi
  simp at this

theorem Pure17.obstruction {N : ℤ} (h : Pure17 N) :
    ∃ x : Fin 16 → ℤ, Function.Injective x ∧ (∀ i, 0 < x i ∧ x i < 3*N) ∧
      17 ≤ (gaps N x).card := by
  have hn := pure_lower h
  obtain ⟨x,d,inj,inside,di,s⟩ := h
  choose a b c abc using (fun k => (s k).2.2)
  let E (i j : Fin 16) := ∃ k, (i = a k ∧ j = b k) ∨ (i = b k ∧ j = c k)
  let G : Graph 16 := ⟨E,a,b,fun k => ⟨k,.inl ⟨rfl,rfl⟩⟩⟩
  refine ⟨x,inj,inside,(graph_iff (by omega : 0 < N) inside inj).mp
    ⟨G,by omega,inside,inj,?_,?_,?_,?_⟩⟩
  · rintro i j ⟨k,e⟩
    have p := (s k).1
    have l := (s k).2.1
    obtain ⟨_,u,v,_⟩ := abc k
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · rintro i j ⟨k,e⟩
    obtain ⟨l,u,v,_⟩ := abc k
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl (by omega)
    exact .inr ⟨a k,⟨k,.inl ⟨rfl,rfl⟩⟩,by omega⟩
  · rintro i j ⟨k,e⟩
    obtain ⟨_,u,v,r⟩ := abc k
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨c k,⟨k,.inr ⟨rfl,rfl⟩⟩,by omega⟩
    exact .inl (by omega)
  · intro i j e
    change x (b i) - x (a i) = x (b j) - x (a j) at e
    have u := (abc i).2.1
    have v := (abc j).2.1
    exact di (by omega)

namespace Scale64

private def seed (i : Fin 16) : ℤ :=
  if i.val = 0 then 32 else
  if i.val = 1 then 34 else
  if i.val = 2 then 40 else
  if i.val = 3 then 42 else
  if i.val = 4 then 46 else
  if i.val = 5 then 48 else
  if i.val = 6 then 93 else
  if i.val = 7 then 96 else
  if i.val = 8 then 97 else
  if i.val = 9 then 100 else
  if i.val = 10 then 144 else
  if i.val = 11 then 146 else
  if i.val = 12 then 152 else
  if i.val = 13 then 154 else
  if i.val = 14 then 158 else 160
private def lo (i : Fin 17) : Fin 16 :=
  if i.val = 0 then 5 else
  if i.val = 1 then 5 else
  if i.val = 2 then 4 else
  if i.val = 3 then 3 else
  if i.val = 4 then 5 else
  if i.val = 5 then 2 else
  if i.val = 6 then 4 else
  if i.val = 7 then 3 else
  if i.val = 8 then 2 else
  if i.val = 9 then 2 else
  if i.val = 10 then 3 else
  if i.val = 11 then 1 else
  if i.val = 12 then 2 else
  if i.val = 13 then 0 else
  if i.val = 14 then 1 else
  if i.val = 15 then 1 else 0
private def mid (i : Fin 17) : Fin 16 :=
  if i.val = 0 then 7 else
  if i.val = 1 then 8 else
  if i.val = 2 then 7 else
  if i.val = 3 then 6 else
  if i.val = 4 then 9 else
  if i.val = 5 then 6 else
  if i.val = 6 then 9 else
  if i.val = 7 then 8 else
  if i.val = 8 then 7 else
  if i.val = 9 then 8 else
  if i.val = 10 then 9 else
  if i.val = 11 then 6 else
  if i.val = 12 then 9 else
  if i.val = 13 then 6 else
  if i.val = 14 then 7 else
  if i.val = 15 then 8 else 7
private def hi (i : Fin 17) : Fin 16 :=
  if i.val = 0 then 10 else
  if i.val = 1 then 11 else
  if i.val = 2 then 11 else
  if i.val = 3 then 10 else
  if i.val = 4 then 12 else
  if i.val = 5 then 11 else
  if i.val = 6 then 13 else
  if i.val = 7 then 12 else
  if i.val = 8 then 12 else
  if i.val = 9 then 13 else
  if i.val = 10 then 14 else
  if i.val = 11 then 12 else
  if i.val = 12 then 15 else
  if i.val = 13 then 13 else
  if i.val = 14 then 14 else
  if i.val = 15 then 15 else 15


private def layer (i : Fin 16) : ℤ :=
  if i.val < 6 then 0 else if i.val < 10 then 1 else 2

private theorem verify : ∀ k : Fin 17,
    layer (lo k) = 0 ∧ layer (mid k) = 1 ∧ layer (hi k) = 2 ∧
    seed (lo k) ≤ (48 : ℤ) + k.val ∧
    seed (mid k) = seed (lo k) + ((48 : ℤ) + k.val) ∧
    seed (hi k) = seed (mid k) + ((48 : ℤ) + k.val) ∧
    192 ≤ seed (hi k) + ((48 : ℤ) + k.val) := by decide

theorem construct {N : ℤ} (h : 64 ≤ N) : Pure17 N := by
  let x (i : Fin 16) := seed i + layer i * (N-64)
  let d (k : Fin 17) := N-16 + k.val
  have mono (i j : Fin 16) (lt : i < j) : x i < x j := by
    have test : ∀ a b : Fin 16, a < b → seed a < seed b ∧ layer a ≤ layer b := by decide
    obtain ⟨l,r⟩ := test i j lt
    exact add_lt_add_of_lt_of_le l (mul_le_mul_of_nonneg_right r (by omega : 0 ≤ N-64))
  refine ⟨x,d,?_,?_,?_,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with l|l|l
    · exact ((mono i j l).ne eq).elim
    · exact l
    exact ((mono j i l).ne eq.symm).elim
  · intro i
    have test : ∀ a : Fin 16, 0 < seed a ∧ seed a < 192 ∧ 0 ≤ layer a ∧ layer a ≤ 2 := by decide
    obtain ⟨p,u,l,r⟩ := test i
    have m := mul_le_mul_of_nonneg_right r (by omega : 0 ≤ N-64)
    have t := mul_nonneg l (show 0 ≤ N-64 by omega)
    unfold x
    omega
  · intro i j e
    unfold d at e
    exact Fin.ext (by omega)
  · intro k
    obtain ⟨l,m,r,a,b,c,t⟩ := verify k
    refine ⟨by unfold d; omega,by unfold d; omega,lo k,mid k,hi k,?_⟩
    unfold x d
    rw [l,m,r]
    omega
end Scale64

theorem pure17_iff (N : ℤ) : Pure17 N ↔ 64 ≤ N :=
  ⟨pure_lower,Scale64.construct⟩

theorem gaps_at_every_scale (N : ℤ) (h : 64 ≤ N) :
    ∃ x : Fin 16 → ℤ, Function.Injective x ∧ (∀ i, 0 < x i ∧ x i < 3*N) ∧
      17 ≤ (gaps N x).card :=
  (Scale64.construct h).obstruction

end ThreeEdge
#print axioms ThreeEdge.pure17_iff
#print axioms ThreeEdge.gaps_at_every_scale
