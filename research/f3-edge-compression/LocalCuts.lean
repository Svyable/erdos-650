import CutSpectrum
import Mathlib.Tactic.Linarith

/-! A label-free linear feasibility criterion. -/
set_option autoImplicit false
namespace ThreeEdge
open Finset Erdos650Three
variable {n : ℕ} {x : Fin n → ℤ} {N : ℤ} {E : Edges n}

/-- Each condition refers to individual edges or to two fixed cuts. -/
structure Local (N : ℤ) (x : Fin n → ℤ) (E : Edges n) : Prop where
  pos : 0 < N
  inside : ∀ i, 0 < x i ∧ x i < 3*N
  injective : Function.Injective x
  step : ∀ i j, (i,j) ∈ E → x i < x j ∧ x j ≤ x i + N
  prev : ∀ i j, (i,j) ∈ E → x i + x i ≤ x j ∨
    ∃ k, (k,i) ∈ E ∧ x i + x i = x j + x k
  next : ∀ i j, (i,j) ∈ E → 3*N + x i ≤ x j + x j ∨
    ∃ k, (j,k) ∈ E ∧ x j + x j = x i + x k
  distinctL : Set.InjOn (length x) (↑(cut E x N))
  distinctR : Set.InjOn (length x) (↑(cut E x (2*N)))
  first : (cut E x N).card = n+1
  last : n ≤ (cut E x (2*N)).card ∧ (cut E x (2*N)).card ≤ n+1

theorem local_iff : (∃ E, Local N x E) ↔ ∃ G : Graph n, Model G N x := by
  classical
  constructor
  · rintro ⟨F,w⟩
    let e := (Fintype.equivFinOfCardEq
      (show Fintype.card (cut F x N) = n+1 by simp [w.first])).symm
    let G : Graph n := ⟨fun i j => (i,j) ∈ F,fun k => (e k).val.1,fun k => (e k).val.2,
      fun k => (mem_filter.mp (e k).property).1⟩
    refine ⟨G,w.pos,w.inside,w.injective,w.step,w.prev,w.next,?_⟩
    intro i j h
    exact e.injective (Subtype.ext (w.distinctL (e i).property (e j).property h))
  · rintro ⟨G,m⟩
    obtain ⟨H,h,u,d⟩ := m.thin
    obtain ⟨s,t⟩ := h.counts u d
    refine ⟨edges H,h.pos,h.inside,h.injective,?_,?_,?_,cut_inj u _,cut_inj u _,s,t⟩
    · exact fun i j e => h.step i j (edge_mem.mp e)
    · intro i j e
      simpa only [edge_mem] using h.prev i j (edge_mem.mp e)
    · intro i j e
      simpa only [edge_mem] using h.next i j (edge_mem.mp e)

def band (x : Fin n → ℤ) (a b : ℤ) :=
  univ.filter (fun i => a < x i ∧ x i ≤ b)

def Profile (n l m r : ℕ) : Prop := l + m + r = n ∧ n < l*m ∧ n ≤ m*r

theorem Local.profile (w : Local N x E) :
    Profile n (band x 0 N).card (band x N (2*N)).card (band x (2*N) (3*N)).card := by
  have splitBand (a b c : ℤ) (ab : a ≤ b) (bc : b ≤ c) :
      (band x a b).card + (band x b c).card = (band x a c).card := by
    have u : band x a b ∪ band x b c = band x a c := by
      ext i
      simp only [band,mem_union,mem_filter,mem_univ,true_and]
      omega
    have d : Disjoint (band x a b) (band x b c) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      omega
    rw [← card_union_of_disjoint d,u]
  have cap (t : ℤ) :
      (cut E x t).card ≤ (band x (t-N) t).card * (band x t (t+N)).card := by
    rw [← card_product]
    apply card_le_card
    rintro ⟨i,j⟩ h
    obtain ⟨e,l,r⟩ := mem_filter.mp h
    have s := w.step i j e
    change x i ≤ t at l
    change t < x j at r
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ i,by change t-N < x i ∧ x i ≤ t; omega⟩,
      mem_filter.mpr ⟨mem_univ j,by change t < x j ∧ x j ≤ t+N; omega⟩⟩
  have p := w.pos
  refine ⟨?_,?_,?_⟩
  · have all : band x 0 (3*N) = univ := by
      ext i
      simp only [band,mem_filter,mem_univ,true_and,iff_true]
      exact ⟨(w.inside i).1,(w.inside i).2.le⟩
    rw [splitBand 0 N (2*N) (by omega) (by omega),
      splitBand 0 (2*N) (3*N) (by omega) (by omega),all,card_univ,Fintype.card_fin]
  · have h := cap N
    rw [w.first,sub_self,show N+N=2*N by omega] at h
    exact h
  · have h := cap (2*N)
    rw [show 2*N-N=N by omega,show 2*N+N=3*N by omega] at h
    exact w.last.1.trans h

theorem Profile.nine {l m r : ℕ} (p : Profile n l m r) : 9 ≤ n := by
  obtain ⟨s,a,b⟩ := p
  by_contra! h
  have t : n*(l+m+r) ≤ 8*n := by rw [s]; exact Nat.mul_le_mul_right n (by omega)
  have sl : 4 * ((l+r)*m) ≤ (l+m+r)*(l+m+r) := by
    rcases le_total (l+r) m with le|le
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
      rw [hd]
      nlinarith
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
      rw [show l+m+r = (l+r)+m by omega,hd]
      nlinarith
  rw [s,Nat.add_mul] at sl
  rw [s] at t
  nlinarith

def Exclude (limit : ℕ) : Prop :=
  ∀ n < limit, 9 ≤ n → ∀ (N : ℤ) (x : Fin n → ℤ) (E : Edges n),
    Profile n (band x 0 N).card (band x N (2*N)).card (band x (2*N) (3*N)).card →
    ¬ Local N x E

/-- Neither a scale bound nor any global search over labels is required. -/
theorem exclude_iff (r : ℕ) : Exclude r ↔ ShortTest r := by
  rw [short_iff]
  constructor
  · intro no n hn G N _ _ x model
    obtain ⟨F,w⟩ := local_iff.mpr ⟨G,model⟩
    exact no n hn w.profile.nine N x F w.profile w
  · intro c n hn _ N x F _ w
    obtain ⟨G,m⟩ := local_iff.mp ⟨F,w⟩
    obtain ⟨M,b,y,u⟩ := small_model m
    exact c n hn G M u.pos b y u

theorem short_nine : ShortTest 9 :=
  (exclude_iff 9).mp (fun _ h k => (h.not_ge k).elim)

theorem threshold (h : Exclude 16) :
    IsLeast {m : ℕ | f3 m < m} 17 ∧ f3 17 = 16 ∧
    ∀ m, f3 m < m ↔ 17 ≤ m :=
  short_threshold ((exclude_iff 16).mp h)

end ThreeEdge
#print axioms ThreeEdge.local_iff
#print axioms ThreeEdge.Local.profile
#print axioms ThreeEdge.exclude_iff
#print axioms ThreeEdge.short_nine
#print axioms ThreeEdge.threshold
