import F3Book.Fiber456SharpCore
import Mathlib.Data.List.Flatten

namespace F3Book.Sharp456
open Finset

def catalogue : Array (List ℕ) := #[
  [3,8,13,18],
  [4,8,13,18],
  [5,8,13,18],
  [4,9,13,18],
  [5,9,13,18],
  [5,10,13,18],
  [4,9,14,18],
  [5,9,14,18],
  [5,10,14,18],
  [5,10,15,18],
  [4,9,14,19],
  [5,9,14,19],
  [5,10,14,19],
  [5,10,15,19],
  [5,10,15,20],
  [2,7,12],
  [3,7,12],
  [4,7,12],
  [5,7,12],
  [3,8,12],
  [4,8,12],
  [5,8,12],
  [4,9,12],
  [5,9,12],
  [5,10,12],
  [3,8,13],
  [4,8,13],
  [5,8,13],
  [4,9,13],
  [5,9,13],
  [5,10,13],
  [4,9,14],
  [5,9,14],
  [5,10,14],
  [5,10,15],
  [2,7,18],
  [3,7,18],
  [4,7,18],
  [5,7,18],
  [3,8,18],
  [4,8,18],
  [5,8,18],
  [4,9,18],
  [5,9,18],
  [5,10,18],
  [2,13,18],
  [3,13,18],
  [4,13,18],
  [5,13,18],
  [8,13,18],
  [9,13,18],
  [10,13,18],
  [11,13,18],
  [3,14,18],
  [4,14,18],
  [5,14,18],
  [9,14,18],
  [10,14,18],
  [11,14,18],
  [4,15,18],
  [5,15,18],
  [10,15,18],
  [11,15,18],
  [5,16,18],
  [11,16,18],
  [3,8,19],
  [4,8,19],
  [5,8,19],
  [4,9,19],
  [5,9,19],
  [5,10,19],
  [3,14,19],
  [4,14,19],
  [5,14,19],
  [9,14,19],
  [10,14,19],
  [11,14,19],
  [4,15,19],
  [5,15,19],
  [10,15,19],
  [11,15,19],
  [5,16,19],
  [11,16,19],
  [4,9,20],
  [5,9,20],
  [5,10,20],
  [4,15,20],
  [5,15,20],
  [10,15,20],
  [11,15,20],
  [5,16,20],
  [11,16,20],
  [5,10,21],
  [5,16,21],
  [11,16,21],
  [1,6],
  [2,6],
  [3,6],
  [4,6],
  [5,6],
  [2,7],
  [3,7],
  [4,7],
  [5,7],
  [3,8],
  [4,8],
  [5,8],
  [4,9],
  [5,9],
  [5,10],
  [1,12],
  [2,12],
  [3,12],
  [4,12],
  [5,12],
  [7,12],
  [8,12],
  [9,12],
  [10,12],
  [11,12],
  [2,13],
  [3,13],
  [4,13],
  [5,13],
  [8,13],
  [9,13],
  [10,13],
  [11,13],
  [3,14],
  [4,14],
  [5,14],
  [9,14],
  [10,14],
  [11,14],
  [4,15],
  [5,15],
  [10,15],
  [11,15],
  [5,16],
  [11,16],
  [1,18],
  [2,18],
  [3,18],
  [4,18],
  [5,18],
  [7,18],
  [8,18],
  [9,18],
  [10,18],
  [11,18],
  [13,18],
  [14,18],
  [15,18],
  [16,18],
  [17,18],
  [2,19],
  [3,19],
  [4,19],
  [5,19],
  [8,19],
  [9,19],
  [10,19],
  [11,19],
  [14,19],
  [15,19],
  [16,19],
  [17,19],
  [3,20],
  [4,20],
  [5,20],
  [9,20],
  [10,20],
  [11,20],
  [15,20],
  [16,20],
  [17,20],
  [4,21],
  [5,21],
  [10,21],
  [11,21],
  [16,21],
  [17,21],
  [5,22],
  [11,22],
  [17,22],
  [0],
  [1],
  [2],
  [3],
  [4],
  [5],
  [6],
  [7],
  [8],
  [9],
  [10],
  [11],
  [12],
  [13],
  [14],
  [15],
  [16],
  [17],
  [18],
  [19],
  [20],
  [21],
  [22],
  [23]]

def group (i : ℕ) : List ℕ := catalogue[i]?.getD []

def groups (p : List ℕ) : List (List ℕ) := p.map group

def count (p : List ℕ) : ℕ := (p.map fun i => (group i).length).sum

def antichain (G : List ℕ) : Prop :=
  ∀ a∈G, ∀ b∈G, a<b → a/6<b/6 ∧ b%6<a%6

instance (G : List ℕ) : Decidable (antichain G) := by
  unfold antichain
  infer_instance

def chosen (a b c d : Fin 7) : List ℕ :=
  (if a.val<6 then [a.val] else []) ++
  (if b.val<6 then [6+b.val] else []) ++
  (if c.val<6 then [12+c.val] else []) ++
  (if d.val<6 then [18+d.val] else [])

set_option maxHeartbeats 2000000 in
theorem catalogue_covers : ∀ a b c d : Fin 7,
    (chosen a b c d).length > 0 → antichain (chosen a b c d) →
      ∃ i : Fin 209, group i.val = chosen a b c d := by
  decide +kernel

theorem group_size (i : Fin 209) :
    (group i.val).length = if i.val<15 then 4 else if i.val<95 then 3 else
      if i.val<185 then 2 else 1 := by
  revert i
  decide +kernel

theorem size_order_fin (a b : Fin 209) :
    a.val ≤ b.val → (group b.val).length ≤ (group a.val).length := by
  intro h
  rw [group_size a,group_size b]
  split_ifs <;> omega

theorem size_order {a b : ℕ} (hab : a ≤ b) (hb : b < 209) :
    (group b).length ≤ (group a).length :=
  size_order_fin ⟨a,by omega⟩ ⟨b,hb⟩ hab

theorem Valid.sublist {g : Row} {gs hs : List (List ℕ)}
    (h : Valid g gs) (sub : List.Sublist hs gs) : Valid g hs := by
  have hc : List.Sublist (cells hs) (cells gs) := sub.flatten
  have hr : List.Sublist (reps hs) (reps gs) := sub.map _
  exact ⟨h.positive,fun G hG => h.eqs G (sub.subset hG),hc.nodup h.diff,
    fun c hc' c' hc'' => h.diffInj c (hc.subset hc') c' (hc.subset hc''),
    hr.nodup h.sum, fun c hc' c' hc'' => h.sumInj c (hr.subset hc') c' (hr.subset hc'')⟩

theorem count_le {p : List ℕ} {n : ℕ} (h : ∀ i ∈ p, (group i).length ≤ n) :
    count p ≤ p.length*n := by
  induction p with
  | nil => simp [count]
  | cons i p ih =>
    have hi := h i (by simp)
    have hp := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [count,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul] at hp ⊢
    omega

def search : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, total => decide (14 ≤ total)
  | fuel+1, lo, pre, total =>
    if 14 ≤ total then true else
      (List.range' lo (209-lo)).any fun i =>
        decide (14 ≤ total+(group i).length*(fuel+1)) &&
        decide (cells (groups (pre++[i]))).Nodup &&
        good (groups (pre++[i])) &&
        search fuel (i+1) (pre++[i]) (total+(group i).length)

theorem search_complete (fuel lo : ℕ) (pre rest : List ℕ) (total : ℕ)
    {g : Row} (hvalid : Valid g (groups (pre++rest)))
    (hlen : rest.length ≤ fuel) (hlo : ∀ i∈rest, lo ≤ i ∧ i < 209)
    (hsort : rest.Pairwise (·<·)) (hcount : count pre = total)
    (htotal : 14 ≤ total+count rest) :
    search fuel lo pre total = true := by
  induction fuel generalizing lo pre rest total with
  | zero =>
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hr,count] at htotal
    simp [search,htotal]
  | succ fuel ih =>
    by_cases h : 14 ≤ total
    · simp [search,h]
    · cases rest with
      | nil => simp [count] at htotal; exact (h htotal).elim
      | cons i rest =>
        have hi := hlo i (by simp)
        have hlength : rest.length ≤ fuel := by simp at hlen; omega
        have hsort' := List.pairwise_cons.mp hsort
        have hrest : ∀ j∈rest, i+1 ≤ j ∧ j < 209 := by
          intro j hj
          have hlt := hsort'.1 j hj
          have h2 := hlo j (List.mem_cons_of_mem _ hj)
          omega
        have hbound := count_le (p := rest) (n := (group i).length)
          (fun j hj => size_order (by have := hrest j hj; omega) (hrest j hj).2)
        have htotal' : 14 ≤ total+(group i).length+count rest := by
          simpa [count,Nat.add_assoc] using htotal
        have fit : 14 ≤ total+(group i).length*(fuel+1) := by
          have hmul := Nat.mul_le_mul_left (group i).length hlength
          rw [Nat.mul_comm rest.length _] at hbound
          rw [Nat.mul_succ]
          omega
        have subpre : List.Sublist (pre++[i]) (pre++i::rest) := by
          simp [← List.append_assoc]
        have hp : Valid g (groups (pre++[i])) :=
          hvalid.sublist (subpre.map group)
        have hall : Valid g (groups ((pre++[i])++rest)) := by
          simpa [List.append_assoc] using hvalid
        have hcount' : count (pre++[i]) = total+(group i).length := by
          simp [count,List.sum_append,← hcount]
        have hgo := ih (i+1) (pre++[i]) rest (total+(group i).length)
          hall hlength hrest hsort'.2 hcount' (by omega)
        unfold search
        rw [if_neg h]
        apply List.any_eq_true.mpr
        refine ⟨i,List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩,?_⟩
        simp [fit,hp.diff,hp.good,hgo]

def rootCheck (i : ℕ) : Bool :=
  decide (14 ≤ (group i).length*5) &&
  decide (cells (groups [i])).Nodup &&
  good (groups [i]) &&
  search 4 (i+1) [i] (group i).length

theorem search_of_roots (h : ∀ i < 209, rootCheck i = false) :
    search 5 0 [] 0 = false := by
  unfold search
  simp only [if_neg (by decide : ¬14 ≤ 0),Nat.zero_add,List.nil_append]
  change (List.range' 0 (209-0)).any rootCheck = false
  apply List.any_eq_false.mpr
  intro i hi
  have hi' := List.mem_range'.mp hi
  rw [h i (by omega)]
  decide

set_option maxHeartbeats 2000000 in
theorem pilot_root_zero : rootCheck 0 = false := by decide +kernel

#print axioms pilot_root_zero
#print axioms catalogue_covers
#print axioms size_order_fin
#print axioms search_complete
#print axioms search_of_roots
end F3Book.Sharp456
