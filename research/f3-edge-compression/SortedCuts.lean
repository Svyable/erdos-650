import FullCut
import Mathlib.Data.Finset.Sort

/-! Compile all remaining cases into one sorted inventory. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ThreeEdge
open Finset Erdos650Three
variable {n : ℕ} {N : ℤ} {x : Fin n → ℤ} {G : Graph n}

theorem Model.sorted (h : Model G N x) :
    ∃ y : Fin n → ℤ, StrictMono y ∧ ∃ H, Model H N y := by
  classical
  let S := univ.image x
  have sz : S.card = n := by
    unfold S
    rw [card_image_of_injective _ h.injective,card_univ,Fintype.card_fin]
  let y := S.orderEmbOfFin sz
  have pre (k : Fin n) : ∃ i, x i = y k := by
    obtain ⟨i,_,e⟩ := mem_image.mp (show y k ∈ S from S.orderEmbOfFin_mem sz k)
    exact ⟨i,e⟩
  choose u hu using pre
  have ui : Function.Injective u := by
    intro i j e
    exact y.injective (by rw [← hu i,← hu j,e])
  have us : Function.Surjective u := by
    intro i
    have mem : x i ∈ Set.range (S.orderEmbOfFin sz) := by
      rw [range_orderEmbOfFin]
      exact mem_image_of_mem x (mem_univ i)
    obtain ⟨k,hk⟩ := mem
    exact ⟨k,h.injective ((hu k).trans hk)⟩
  let e := Equiv.ofBijective u ⟨ui,us⟩
  have back (i : Fin n) : e (e.symm i) = i := e.apply_symm_apply i
  let H : Graph n := ⟨fun i j => G.edge (e i) (e j),
    fun k => e.symm (G.src k), fun k => e.symm (G.dst k),
    fun k => by rw [back,back]; exact G.used k⟩
  have inc : StrictMono (fun i => x (e i)) := by
    intro a b lt
    change x (u a) < x (u b)
    rw [hu,hu]
    exact y.strictMono lt
  refine ⟨_,inc,H,h.pos,fun i => h.inside (e i),inc.injective,
    fun i j p => h.step _ _ p,?_,?_,?_⟩
  · intro i j p
    rcases h.prev (e i) (e j) p with q|⟨k,f,t⟩
    · exact .inl q
    exact .inr ⟨e.symm k,by change G.edge (e (e.symm k)) (e i); rwa [back],
      by simpa only [back] using t⟩
  · intro i j p
    rcases h.next (e i) (e j) p with q|⟨k,f,t⟩
    · exact .inl q
    exact .inr ⟨e.symm k,by change G.edge (e j) (e (e.symm k)); rwa [back],
      by simpa only [back] using t⟩
  · intro i j t
    apply h.different
    simpa only [H,back] using t

/-- Enumerate n, then l, then m. The right count is forced. -/
def cells : List (ℕ × ℕ × ℕ) :=
  (List.range 16).flatMap fun n =>
    (List.range (n+1)).flatMap fun l =>
      (List.range (n-l+1)).flatMap fun m =>
        let r := n-l-m
        if n < l*m ∧ n ≤ m*r ∧ ¬ (2 ≤ l ∧ 2 ≤ m ∧ l*m = n+1 ∧ r ≤ l)
        then [(l,m,r)] else []

theorem inventory : cells.length = 81 := by decide +kernel

theorem in_cells {E : Edges n} (w : Local N x E) (hn : n < 16) :
    ((band x 0 N).card,(band x N (2*N)).card,(band x (2*N) (3*N)).card) ∈ cells := by
  let l := (band x 0 N).card
  let m := (band x N (2*N)).card
  let r := (band x (2*N) (3*N)).card
  have h : Profile n l m r := w.profile
  obtain ⟨s,a,b⟩ := h
  have ok : ¬ (2 ≤ l ∧ 2 ≤ m ∧ l*m = n+1 ∧ r ≤ l) := by
    rintro ⟨hl,hm,e,t⟩
    exact (w.full_left hl hm e).not_ge t
  refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,?_⟩
  refine List.mem_flatMap.mpr ⟨l,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),?_⟩
  change (l,m,r) ∈ (if n < l*m ∧ n ≤ m*(n-l-m) ∧
    ¬ (2 ≤ l ∧ 2 ≤ m ∧ l*m = n+1 ∧ n-l-m ≤ l) then [(l,m,n-l-m)] else [])
  rw [show n-l-m = r by omega,if_pos ⟨a,b,ok⟩]
  exact List.mem_singleton.mpr rfl

def Clear (p : ℕ × ℕ × ℕ) : Prop :=
  ∀ (N : ℤ) (x : Fin (p.1 + p.2.1 + p.2.2) → ℤ) (E : Edges (p.1 + p.2.1 + p.2.2)),
    StrictMono x → (band x 0 N).card = p.1 → (band x N (2*N)).card = p.2.1 →
    (band x (2*N) (3*N)).card = p.2.2 → ¬ Local N x E

theorem sorted_threshold (cert : ∀ p ∈ cells, Clear p) :
    IsLeast {m : ℕ | f3 m < m} 17 ∧ f3 17 = 16 ∧
    ∀ m, f3 m < m ↔ 17 ≤ m := by
  apply apex
  intro n hn G N _ _ x m
  obtain ⟨y,inc,H,M⟩ := m.sorted
  obtain ⟨F,w⟩ := local_iff.mpr ⟨H,M⟩
  have c := cert _ (in_cells w hn)
  unfold Clear at c
  dsimp only at c
  rw [w.profile.1] at c
  exact c N y F inc rfl rfl rfl w

end ThreeEdge
#print axioms ThreeEdge.Model.sorted
#print axioms ThreeEdge.inventory
#print axioms ThreeEdge.in_cells
#print axioms ThreeEdge.sorted_threshold
