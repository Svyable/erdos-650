import Midpoints

/-! Select one residue class per designated length, then count all cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThreeEdge
open Finset Erdos650Three
variable {n : ℕ} {G : Graph n} {N : ℤ} {x : Fin n → ℤ}

def length (x : Fin n → ℤ) (p : Fin n × Fin n) := x p.2 - x p.1

def UniqueCuts (G : Graph n) (x : Fin n → ℤ) : Prop :=
  ∀ t i j a b, G.edge i j → G.edge a b →
    x i ≤ t → t < x j → x a ≤ t → t < x b →
    x j - x i = x b - x a → i = a ∧ j = b

def steps (G : Graph n) (x : Fin n → ℤ) :=
  univ.image (fun k => x (G.dst k) - x (G.src k))

/-- ShortTest permits independent phases. Within each selected step retain
only edges congruent to its representative. No common phase is required. -/
theorem Model.thin (m : Model G N x) :
    ∃ H : Graph n, Model H N x ∧ UniqueCuts H x ∧
      ∀ i j, H.edge i j → x j - x i ∈ steps H x := by
  classical
  let d (k : Fin (n+1)) := x (G.dst k) - x (G.src k)
  let E (i j : Fin n) := G.edge i j ∧
    ∃ k, x j - x i = d k ∧ d k ∣ x i - x (G.src k)
  let H : Graph n := ⟨E,G.src,G.dst,fun k => ⟨G.used k,k,rfl,by simp⟩⟩
  refine ⟨H,⟨m.pos,m.inside,m.injective,fun i j e => m.step i j e.1,?_,?_,m.different⟩,?_,?_⟩
  · rintro i j ⟨e,k,h,dv⟩
    rcases m.prev i j e with l|⟨a,f,t⟩
    · exact .inl l
    refine .inr ⟨a,⟨f,k,by omega,?_⟩,t⟩
    rw [show x a - x (G.src k) = (x i - x (G.src k)) - d k by omega]
    exact Int.dvd_sub dv (dvd_refl _)
  · rintro i j ⟨e,k,h,dv⟩
    rcases m.next i j e with l|⟨a,f,t⟩
    · exact .inl l
    refine .inr ⟨a,⟨f,k,by omega,?_⟩,t⟩
    rw [show x j - x (G.src k) = (x i - x (G.src k)) + d k by omega]
    exact Int.dvd_add dv (dvd_refl _)
  · rintro t i j a b ⟨_,k,h,u⟩ ⟨_,s,g,v⟩ l r p q eq
    have ks : k = s := m.different (show d k = d s by omega)
    subst s
    have ai : d k ∣ x a - x i := by
      rw [show x a - x i = (x a - x (G.src k)) - (x i - x (G.src k)) by omega]
      exact Int.dvd_sub v u
    have ia : d k ∣ x i - x a := by
      rw [show x i - x a = (x i - x (G.src k)) - (x a - x (G.src k)) by omega]
      exact Int.dvd_sub u v
    have same : x i = x a := by
      rcases lt_trichotomy (x i) (x a) with lt|e|gt
      · have := Int.le_of_dvd (show 0 < x a - x i by omega) ai
        omega
      · exact e
      · have := Int.le_of_dvd (show 0 < x i - x a by omega) ia
        omega
    exact ⟨m.injective same,m.injective (by omega)⟩
  · rintro i j ⟨_,k,h,_⟩
    exact mem_image.mpr ⟨k,mem_univ _,h.symm⟩

/-- A length d crosses every cut t with d ≤ t < 3N-d. -/
theorem Model.cross (m : Model G N x) {t d : ℤ} (lo : d ≤ t) (hi : t+d < 3*N)
    {i j : Fin n} (e : G.edge i j) (h : x j - x i = d) :
    ∃ a b, G.edge a b ∧ x a ≤ t ∧ t < x b ∧ x b - x a = d := by
  have go (k : ℕ) (i j : Fin n) (e : G.edge i j) (h : x j - x i = d)
      (near : x i - t ≤ k ∧ t + 1 - x j ≤ k) :
      ∃ a b, G.edge a b ∧ x a ≤ t ∧ t < x b ∧ x b - x a = d := by
    induction k generalizing i j with
    | zero => exact ⟨i,j,e,by omega,by omega,h⟩
    | succ k ih =>
      have pos := (m.step i j e).1
      by_cases l : x i ≤ t
      · by_cases r : t < x j
        · exact ⟨i,j,e,l,r,h⟩
        rcases m.next i j e with u|⟨a,f,v⟩
        · omega
        exact ih j a f (by omega) (by omega)
      rcases m.prev i j e with u|⟨a,f,v⟩
      · omega
      exact ih a i f (by omega) (by omega)
  exact go ((x i - t).toNat + (t + 1 - x j).toNat) i j e h (by omega)

def cut (E : Edges n) (x : Fin n → ℤ) (t : ℤ) : Edges n :=
  E.filter fun p => x p.1 ≤ t ∧ t < x p.2

noncomputable def edges (G : Graph n) : Edges n := by
  classical
  exact univ.filter fun p => G.edge p.1 p.2

@[simp] theorem edge_mem {p : Fin n × Fin n} : p ∈ edges G ↔ G.edge p.1 p.2 := by
  classical
  simp [edges]

theorem Model.spectrum (m : Model G N x)
    (only : ∀ i j, G.edge i j → x j - x i ∈ steps G x)
    (t d : ℤ) (lo : d ≤ t) (hi : t+d < 3*N) :
    ((cut (edges G) x t).image (length x)).filter (· ≤ d) =
      (steps G x).filter (· ≤ d) := by
  ext a
  constructor
  · intro h
    obtain ⟨ha,le⟩ := mem_filter.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨only _ _ (edge_mem.mp (mem_filter.mp hp).1),le⟩
  · intro h
    obtain ⟨ha,le⟩ := mem_filter.mp h
    obtain ⟨k,_,e⟩ := mem_image.mp ha
    obtain ⟨i,j,f,l,r,g⟩ := m.cross (t := t) (le.trans lo) (by omega) (G.used k) e
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨edge_mem.mpr f,l,r⟩,g⟩,le⟩

theorem cut_inj (u : UniqueCuts G x) (t : ℤ) :
    Set.InjOn (length x) (↑(cut (edges G) x t)) := by
  intro p hp q hq e
  obtain ⟨a,l,r⟩ := mem_filter.mp hp
  obtain ⟨b,s,v⟩ := mem_filter.mp hq
  obtain ⟨i,j⟩ := u t _ _ _ _ (edge_mem.mp a) (edge_mem.mp b) l r s v e
  exact Prod.ext i j

theorem Model.counts (m : Model G N x) (u : UniqueCuts G x)
    (only : ∀ i j, G.edge i j → x j - x i ∈ steps G x) :
    (cut (edges G) x N).card = n+1 ∧
      n ≤ (cut (edges G) x (2*N)).card ∧ (cut (edges G) x (2*N)).card ≤ n+1 := by
  have p := m.pos
  have size : (steps G x).card = n+1 := by
    unfold steps
    rw [card_image_of_injective _ m.different,card_univ,Fintype.card_fin]
  have le : ∀ d ∈ steps G x, d ≤ N := by
    intro d hd
    obtain ⟨k,_,e⟩ := mem_image.mp hd
    have := (m.step _ _ (G.used k)).2
    change x (G.dst k) - x (G.src k) = d at e
    omega
  have upper (t : ℤ) : (cut (edges G) x t).card ≤ n+1 := by
    rw [← card_image_of_injOn (cut_inj u t),← size]
    apply card_le_card
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact only _ _ (edge_mem.mp (mem_filter.mp hq).1)
  have lower (t d : ℤ) (lo : d ≤ t) (hi : t+d < 3*N) :
      ((steps G x).filter (· ≤ d)).card ≤ (cut (edges G) x t).card := by
    rw [← m.spectrum only t d lo hi]
    exact (card_filter_le _ _).trans card_image_le
  have a := lower N N le_rfl (by omega)
  rw [filter_eq_self.mpr le,size] at a
  refine ⟨le_antisymm (upper N) a,?_,upper _⟩
  have sub : (steps G x).erase N ⊆ (steps G x).filter (· ≤ N-1) := by
    intro d hd
    obtain ⟨ne,h⟩ := mem_erase.mp hd
    have := le d h
    exact mem_filter.mpr ⟨h,by omega⟩
  have e := (card_le_card sub).trans (lower (2*N) (N-1) (by omega) (by omega))
  by_cases h : N ∈ steps G x
  · rw [card_erase_of_mem h,size] at e
    omega
  · rw [erase_eq_of_notMem h,size] at e
    omega

end ThreeEdge
#print axioms ThreeEdge.Model.thin
#print axioms ThreeEdge.Model.cross
#print axioms ThreeEdge.Model.spectrum
#print axioms ThreeEdge.Model.counts
