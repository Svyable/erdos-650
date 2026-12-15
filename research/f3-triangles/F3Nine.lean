import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
set_option warningAsError true
open scoped BigOperators
namespace Erdos650Packing

structure Packing (G T : Finset ℕ) (tri : ℕ → Finset ℕ) : Prop where
  sub : ∀ a ∈ T, tri a ⊆ G
  card : ∀ a ∈ T, (tri a).card = 3
  disjointEdges : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ u v, u ≠ v →
    u ∈ tri a → v ∈ tri a → u ∈ tri b → v ∈ tri b → False

def incidence (T : Finset ℕ) (tri : ℕ → Finset ℕ) (v : ℕ) : Finset ℕ :=
  T.filter (fun a => v ∈ tri a)
def adj (T : Finset ℕ) (tri : ℕ → Finset ℕ) (v : ℕ) : Finset ℕ :=
  (incidence T tri v).biUnion (fun a => (tri a).erase v)

theorem adj_card {G T : Finset ℕ} {tri : ℕ → Finset ℕ} (h : Packing G T tri) (v : ℕ) :
    (adj T tri v).card = 2*(incidence T tri v).card := by
  unfold adj
  rw [Finset.card_biUnion]
  · calc
      ∑ a ∈ incidence T tri v, ((tri a).erase v).card = ∑ _a ∈ incidence T tri v, 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        rw [Finset.card_erase_of_mem ha'.2, h.card a ha'.1]
      _ = _ := by simp [Nat.mul_comm]
  · intro a ha b hb hab
    change a ∈ incidence T tri v at ha
    change b ∈ incidence T tri v at hb
    obtain ⟨ha,hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hvb⟩ := Finset.mem_filter.mp hb
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨hu,hua⟩ := Finset.mem_erase.mp hu
    obtain ⟨_,hub⟩ := Finset.mem_erase.mp hu'
    exact h.disjointEdges a ha b hb hab u v hu hua hva hub hvb

theorem adj_sub {G T : Finset ℕ} {tri : ℕ → Finset ℕ} (h : Packing G T tri) (v : ℕ) :
    adj T tri v ⊆ G.erase v := by
  intro u hu
  obtain ⟨a,ha,hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨ha,_⟩ := Finset.mem_filter.mp ha
  obtain ⟨hu,hua⟩ := Finset.mem_erase.mp hu
  exact Finset.mem_erase.mpr ⟨hu,h.sub a ha hua⟩

theorem incidence_sum {G T : Finset ℕ} {tri : ℕ → Finset ℕ} (h : Packing G T tri) :
    ∑ v ∈ G, (incidence T tri v).card = 3*T.card := by
  calc
    ∑ v ∈ G, (incidence T tri v).card = ∑ v ∈ G, ∑ a ∈ T, if v ∈ tri a then 1 else 0 := by
      simp only [incidence, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ a ∈ T, ∑ v ∈ G, if v ∈ tri a then 1 else 0 := Finset.sum_comm
    _ = ∑ a ∈ T, (tri a).card := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hv => ⟨h.sub a ha hv,hv⟩⟩
    _ = 3*T.card := by
      rw [show ∑ a ∈ T, (tri a).card = ∑ _a ∈ T, 3 from Finset.sum_congr rfl h.card]
      simp [Nat.mul_comm]

theorem count_le {G T : Finset ℕ} {tri : ℕ → Finset ℕ} (h : Packing G T tri) (hg : G.card ≤ 8) : T.card ≤ 8 := by
  have hinc (v : ℕ) (hv : v ∈ G) : (incidence T tri v).card ≤ 3 := by
    have hh := Finset.card_le_card (adj_sub h v)
    rw [adj_card h v, Finset.card_erase_of_mem hv] at hh
    omega
  have hh : ∑ v ∈ G, (incidence T tri v).card ≤ ∑ _v ∈ G, 3 := Finset.sum_le_sum hinc
  rw [incidence_sum h] at hh
  simp at hh
  omega

theorem no_two_missing {G T : Finset ℕ} {tri : ℕ → Finset ℕ} (h : Packing G T tri)
    (hg : G.card ≤ 8) (ht : G.card ≤ T.card) {u v w : ℕ} (hu : u ∈ G) (hv : v ∈ G) (hw : w ∈ G)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hnv : v ∉ adj T tri u) (hnw : w ∉ adj T tri u) : False := by
  have hinc (x : ℕ) (hx : x ∈ G) : (incidence T tri x).card ≤ 3 := by
    have hh := Finset.card_le_card (adj_sub h x)
    rw [adj_card h x, Finset.card_erase_of_mem hx] at hh
    omega
  have hsmall : adj T tri u ⊆ ((G.erase u).erase v).erase w := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, adj_sub h u hz⟩⟩
    · intro he; subst z; exact hnw hz
    · intro he; subst z; exact hnv hz
  have huc := Finset.card_le_card hsmall
  have hv' : v ∈ G.erase u := Finset.mem_erase.mpr ⟨huv.symm,hv⟩
  have hw' : w ∈ (G.erase u).erase v := Finset.mem_erase.mpr ⟨hvw.symm,Finset.mem_erase.mpr ⟨huw.symm,hw⟩⟩
  rw [adj_card h u, Finset.card_erase_of_mem hw', Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu] at huc
  have hlt : (incidence T tri u).card < 3 := by omega
  have hh : ∑ v ∈ G, (incidence T tri v).card < ∑ _v ∈ G, 3 := Finset.sum_lt_sum hinc ⟨u,hu,hlt⟩
  rw [incidence_sum h] at hh
  simp at hh
  omega

#print axioms count_le
#print axioms no_two_missing
end Erdos650Packing
open scoped BigOperators
namespace Erdos650Packing

private theorem chosen_start (X N a : ℕ) (ha : 0 < a) (haN : a ≤ N)
    (hT : a < N ∨ ¬ N ∣ X) :
    ∃ c : ℕ, X < c ∧ c+2*a < X+3*N ∧ a ∣ c ∧
      (2*a ≤ N → ¬ (2*a) ∣ c) ∧
      (2*a ≤ N → N ∣ X → c+4*a < X+3*N) := by
  by_cases hs : 2*a ≤ N
  · by_cases hspecial : 2*a = N ∧ N ∣ X
    · refine ⟨X+a, by omega, by omega, ?_, ?_, ?_⟩
      · exact Nat.dvd_add (Nat.dvd_trans (by rw [← hspecial.1]; exact dvd_mul_left _ _) hspecial.2) (dvd_refl _)
      · intro _ hh
        have h := Nat.dvd_sub hh (show 2*a ∣ X by rw [hspecial.1]; exact hspecial.2)
        rw [Nat.add_sub_cancel_left] at h
        have := Nat.le_of_dvd ha h
        omega
      · omega
    · let c := 2*a*((X+a)/(2*a))+a
      have hdiv := Nat.mod_add_div (X+a) (2*a)
      have hmod := Nat.mod_lt (X+a) (by omega : 0 < 2*a)
      have hc : X<c ∧ c≤X+2*a := by dsimp [c]; omega
      refine ⟨c, hc.1, by omega, ?_, ?_, ?_⟩
      · exact ⟨2*((X+a)/(2*a))+1, by dsimp [c]; ring⟩
      · intro _ hh
        have h := Nat.dvd_sub hh (dvd_mul_right (2*a) ((X+a)/(2*a)))
        change 2*a ∣ (2*a*((X+a)/(2*a))+a)-2*a*((X+a)/(2*a)) at h
        rw [Nat.add_sub_cancel_left] at h
        have := Nat.le_of_dvd ha h
        omega
      · intro _ hNX
        have hlt : 2*a<N := by omega
        omega
  · let c := a*(X/a+1)
    have hdiv := Nat.mod_add_div X a
    have hmod := Nat.mod_lt X ha
    have hc : X<c ∧ c≤X+a := by dsimp [c]; rw [Nat.mul_add, Nat.mul_one]; omega
    have hlast : c+2*a < X+3*N := by
      rcases hT with hlt | hn
      · omega
      · by_cases heq : a=N
        · have hm : X%a ≠ 0 := by
            intro hz
            exact hn (heq ▸ Nat.dvd_of_mod_eq_zero hz)
          dsimp [c]
          rw [Nat.mul_add,Nat.mul_one]
          omega
        · omega
    exact ⟨c,hc.1,hlast,dvd_mul_right _ _,by omega,by omega⟩

private def triangle (c : ℕ → ℕ) (a : ℕ) : Finset ℕ := {c a,c a+a,c a+2*a}

private theorem triangle_card (c : ℕ → ℕ) (a : ℕ) (ha : 0<a) :
    (triangle c a).card = 3 := by
  unfold triangle
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega)]
  simp

private theorem triangle_gap (c : ℕ → ℕ) (a u v : ℕ)
    (hu : u ∈ triangle c a) (hv : v ∈ triangle c a) (hlt : u<v) :
    v-u=a ∨ (v-u=2*a ∧ u=c a) := by
  simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> omega

private theorem triangle_dvd (c : ℕ → ℕ) (a u : ℕ) (hc : a∣c a)
    (hu : u∈triangle c a) : a∣u := by
  simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact hc
  · exact Nat.dvd_add hc (dvd_refl _)
  · exact Nat.dvd_add hc (dvd_mul_left _ _)

private theorem triangle_edges {N : ℕ} {T : Finset ℕ} {c : ℕ → ℕ}
    (hN : ∀ a∈T, 0<a ∧ a≤N) (hc : ∀ a∈T, a∣c a)
    (hodd : ∀ a∈T, 2*a≤N → ¬2*a∣c a) :
    ∀ a∈T, ∀ b∈T, a≠b → ∀ u v, u≠v → u∈triangle c a → v∈triangle c a →
      u∈triangle c b → v∈triangle c b → False := by
  intro a ha b hb hab u v huv hua hva hub hvb
  have aux (u v : ℕ) (hlt : u<v) (hua : u∈triangle c a) (hva : v∈triangle c a)
      (hub : u∈triangle c b) (hvb : v∈triangle c b) : False := by
    rcases triangle_gap c a u v hua hva hlt with h1|⟨h1,hu⟩ <;>
      rcases triangle_gap c b u v hub hvb hlt with h2|⟨h2,hu'⟩
    · omega
    · have he : a=2*b := by omega
      have hdiv := triangle_dvd c a u (hc a ha) hua
      rw [he,hu'] at hdiv
      exact hodd b hb (by have := hN a ha; omega) hdiv
    · have he : b=2*a := by omega
      have hdiv := triangle_dvd c b u (hc b hb) hub
      rw [he,hu] at hdiv
      exact hodd a ha (by have := hN b hb; omega) hdiv
    · omega
  rcases lt_or_gt_of_ne huv with h|h
  · exact aux u v h hua hva hub hvb
  · exact aux v u h hva hua hvb hub

#print axioms chosen_start
#print axioms triangle_edges
private theorem mem_adj {T : Finset ℕ} {c : ℕ → ℕ} {u v : ℕ} :
    v∈adj T (triangle c) u ↔ ∃ b∈T, u∈triangle c b ∧ v∈triangle c b ∧ v≠u := by
  unfold adj incidence
  constructor
  · intro hv
    obtain ⟨b,hb,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hb,hu⟩ := Finset.mem_filter.mp hb
    obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
    exact ⟨b,hb,hu,hv,hne⟩
  · rintro ⟨b,hb,hu,hv,hne⟩
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hu⟩,Finset.mem_erase.mpr ⟨hne,hv⟩⟩

private theorem count_le_card {G T : Finset ℕ} {tri : ℕ → Finset ℕ} (h : Packing G T tri) (hg : G.card≤8) : T.card≤G.card := by
  have hinc (v : ℕ) (hv : v∈G) : (incidence T tri v).card≤3 := by
    have hh := Finset.card_le_card (adj_sub h v)
    rw [adj_card h v,Finset.card_erase_of_mem hv] at hh
    omega
  have hh : ∑ v∈G, (incidence T tri v).card ≤ ∑ _v∈G, 3 := Finset.sum_le_sum hinc
  rw [incidence_sum h] at hh
  simp at hh
  omega

theorem full_int (N X : ℕ) (A G : Finset ℕ) (hA : ∀ a∈A, 0<a ∧ a≤N) (hcard : A.card≤9)
    (hG : ∀ b∈G, X<b ∧ b<X+3*N)
    (hcover : ∀ a∈A, ∀ b, X<b → b<X+3*N → a∣b → b∈G) : A.card≤G.card := by
  classical
  by_contra! hg
  have hg8 : G.card≤8 := by omega
  let T := A.filter (fun a => a<N ∨ ¬N∣X)
  have hTsub : T⊆A := Finset.filter_subset _ _
  have hTN : ∀ a∈T, 0<a ∧ a≤N := fun a ha => hA a (hTsub ha)
  have hT0 : A.erase N ⊆ T := by
    intro a ha
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_filter.mpr ⟨ha,Or.inl (by have := hA a ha; omega)⟩
  have ht8 : G.card≤T.card := by
    have hh := Finset.card_le_card hT0
    by_cases hn : N∈A
    · rw [Finset.card_erase_of_mem hn] at hh
      omega
    · rw [Finset.erase_eq_of_notMem hn] at hh
      omega
  have hs : ∀ a∈T, ∃ c : ℕ, X<c ∧ c+2*a<X+3*N ∧ a∣c ∧ (2*a≤N → ¬2*a∣c) ∧
      (2*a≤N → N∣X → c+4*a<X+3*N) := by
    intro a ha
    exact chosen_start X N a (hTN a ha).1 (hTN a ha).2 (Finset.mem_filter.mp ha).2
  let c (a : ℕ) : ℕ := if ha : a∈T then Classical.choose (hs a ha) else 0
  have H (a : ℕ) (ha : a∈T) : X<c a ∧ c a+2*a<X+3*N ∧ a∣c a ∧
      (2*a≤N → ¬2*a∣c a) ∧ (2*a≤N → N∣X → c a+4*a<X+3*N) := by
    simpa [c,ha] using Classical.choose_spec (hs a ha)
  have hp : Packing G T (triangle c) := by
    refine ⟨?_,fun a ha => triangle_card c a (hTN a ha).1, triangle_edges hTN (fun a ha => (H a ha).2.2.1) (fun a ha => (H a ha).2.2.2.1)⟩
    intro a ha b hb
    have hh := H a ha
    apply hcover a (hTsub ha) b
    · simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl|rfl|rfl <;> omega
    · simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl|rfl|rfl <;> omega
    · exact triangle_dvd c a b hh.2.2.1 hb
  have htG := count_le_card hp hg8
  have hex : N∈A ∧ N∣X := by
    by_contra hn
    have he : T=A := by
      ext a
      constructor
      · exact fun ha => hTsub ha
      · intro ha
        apply Finset.mem_filter.mpr
        refine ⟨ha,?_⟩
        by_cases heq : a=N
        · subst a
          exact Or.inr fun hd => hn ⟨ha,hd⟩
        · exact Or.inl (by have := hA a ha; omega)
    rw [he] at htG
    omega
  have hTlt : ∀ a∈T, a<N := fun a ha => ((Finset.mem_filter.mp ha).2).resolve_right (by simpa using hex.2)
  have hNpos : 0<N := (hA N hex.1).1
  have hyG : X+N∈G := hcover N hex.1 _ (by omega) (by omega) (Nat.dvd_add hex.2 (dvd_refl _))
  have hGpos : 0<G.card := Finset.card_pos.mpr ⟨_,hyG⟩
  have hG7 : 7≤G.card := by
    by_contra! hG6
    have hinc (v : ℕ) (hv : v∈G) : (incidence T (triangle c) v).card≤2 := by
      have hh := Finset.card_le_card (adj_sub hp v)
      rw [adj_card hp v,Finset.card_erase_of_mem hv] at hh
      omega
    have hh : ∑ v∈G, (incidence T (triangle c) v).card ≤ ∑ _v∈G, 2 := Finset.sum_le_sum hinc
    rw [incidence_sum hp] at hh
    simp at hh
    omega
  by_cases hsmall : ∃ a∈T, 2*a≤N
  · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let a := T.min' hne
    have ha : a∈T := Finset.min'_mem T hne
    have hmin : ∀ b∈T, a≤b := fun b hb => Finset.min'_le T b hb
    obtain ⟨b,hb,hbs⟩ := hsmall
    have has : 2*a≤N := by have := hmin b hb; omega
    have ha0 := (hTN a ha).1
    have hh := H a ha
    have htail := hh.2.2.2.2 has hex.2
    let u := c a+3*a
    let v := c a+2*a
    let w := c a+4*a
    have hmem (j : ℕ) (hj : j≤4) : c a+j*a∈G := by
      have hj' : j*a≤4*a := Nat.mul_le_mul_right a hj
      exact hcover a (hTsub ha) _ (by omega) (by omega) (Nat.dvd_add hh.2.2.1 (dvd_mul_left _ _))
    have hu : u∈G := hmem 3 (by decide)
    have hv : v∈G := hmem 2 (by decide)
    have hw : w∈G := hmem 4 (by decide)
    have huout : u∉triangle c a := by
      intro hmem
      simp only [triangle,Finset.mem_insert,Finset.mem_singleton,u] at hmem
      omega
    have hvno : v∉adj T (triangle c) u := by
      intro hadj
      obtain ⟨b,hb,hub,hvb,_⟩ := mem_adj.mp hadj
      have hg := triangle_gap c b v u hvb hub (by dsimp [v,u]; omega)
      have hba : a≤b := hmin b hb
      have he : b=a := by dsimp [v,u] at hg; omega
      subst b
      exact huout hub
    have hwno : w∉adj T (triangle c) u := by
      intro hadj
      obtain ⟨b,hb,hub,hwb,_⟩ := mem_adj.mp hadj
      have hg := triangle_gap c b u w hub hwb (by dsimp [u,w]; omega)
      have hba : a≤b := hmin b hb
      have he : b=a := by dsimp [u,w] at hg; omega
      subst b
      exact huout hub
    exact no_two_missing hp hg8 ht8 hu hv hw (by dsimp [u,v]; omega) (by dsimp [u,w]; omega)
      (by dsimp [v,w]; omega) hvno hwno
  · have hlarge : ∀ a∈T, N<2*a := by
      intro a ha
      by_contra! hh
      exact hsmall ⟨a,ha,hh⟩
    have hN : 0<N := (hA N hex.1).1
    let y := X+N
    let z := X+2*N
    have hy : y∈G := hcover N hex.1 y (by dsimp [y]; omega) (by dsimp [y]; omega) (Nat.dvd_add hex.2 (dvd_refl _))
    have hz : z∈G := hcover N hex.1 z (by dsimp [z]; omega) (by dsimp [z]; omega) (Nat.dvd_add hex.2 (dvd_mul_left _ _))
    have hyz : y<z := by dsimp [y,z]; omega
    have hzy : z∉adj T (triangle c) y := by
      intro hh
      obtain ⟨b,hb,hyb,hzb,_⟩ := mem_adj.mp hh
      have hg := triangle_gap c b y z hyb hzb hyz
      have hb1 := hTlt b hb
      have hb2 := hlarge b hb
      dsimp [y,z] at hg
      omega
    have hyzno : y∉adj T (triangle c) z := by
      intro hh
      obtain ⟨b,hb,hzb,hyb,_⟩ := mem_adj.mp hh
      exact hzy (mem_adj.mpr ⟨b,hb,hyb,hzb,by omega⟩)
    have far (u v : ℕ) (hv : v∈adj T (triangle c) u) : 2*u+N<2*v ∨ 2*v+N<2*u := by
      obtain ⟨b,hb,hub,hvb,hne⟩ := mem_adj.mp hv
      have hb2 := hlarge b hb
      rcases lt_or_gt_of_ne hne with h|h
      · have hh := triangle_gap c b v u hvb hub h
        omega
      · have hh := triangle_gap c b u v hub hvb h
        omega
    let L := G.filter (fun u => 2*u<2*X+N)
    let R := G.filter (fun u => 2*X+5*N<2*u)
    have hside (S : Finset ℕ) (hsub : S⊆G)
        (hclose : ∀ u∈S, ∀ v∈S, ¬(2*u+N<2*v ∨ 2*v+N<2*u)) : S.card≤2 := by
      by_contra! hh
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u,hu⟩ := hne
      have hcard : 1<(S.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
      obtain ⟨v,hv,w,hw,hvw⟩ := Finset.one_lt_card.mp hcard
      obtain ⟨hvu,hv⟩ := Finset.mem_erase.mp hv
      obtain ⟨hwu,hw⟩ := Finset.mem_erase.mp hw
      exact no_two_missing hp hg8 ht8 (hsub hu) (hsub hv) (hsub hw) hvu.symm hwu.symm hvw
        (fun h => hclose u hu v hv (far u v h)) (fun h => hclose u hu w hw (far u w h))
    have hL : L.card≤2 := by
      apply hside L (Finset.filter_subset _ _)
      intro u hu v hv
      obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
      have hu'' := hG u hu
      have hv'' := hG v hv
      omega
    have hR : R.card≤2 := by
      apply hside R (Finset.filter_subset _ _)
      intro u hu v hv
      obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
      have hu'' := hG u hu
      have hv'' := hG v hv
      omega
    have hsub : G⊆insert y (insert z (L∪R)) := by
      intro u hu
      by_cases huy : u=y
      · simp [huy]
      by_cases huz : u=z
      · simp [huz]
      have h1 : u∈adj T (triangle c) y := by
        by_contra hh
        exact no_two_missing hp hg8 ht8 hy hz hu (by omega) (fun he => huy he.symm) (fun he => huz he.symm) hzy hh
      have h2 : u∈adj T (triangle c) z := by
        by_contra hh
        exact no_two_missing hp hg8 ht8 hz hy hu (by omega) (fun he => huz he.symm) (fun he => huy he.symm) hyzno hh
      have f1 := far y u h1
      have f2 := far z u h2
      have hh : 2*u<2*X+N ∨ 2*X+5*N<2*u := by dsimp [y,z] at f1 f2; omega
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      rcases hh with hh|hh
      · exact Finset.mem_union_left R (Finset.mem_filter.mpr ⟨hu,hh⟩)
      · exact Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hu,hh⟩)
    have hcardG := Finset.card_le_card hsub
    have hcardL := Finset.card_union_le L R
    have hcard1 := Finset.card_insert_le (a:=z) (s:=L∪R)
    have hcard2 := Finset.card_insert_le (a:=y) (s:=insert z (L∪R))
    omega

#print axioms full_int
end Erdos650Packing
namespace Erdos650Three

def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}

noncomputable def Neighbors (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌈x + 3 * (N : ℝ)⌉₊ + 1)).filter
    (fun b => (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b)

theorem mem_neighbors {N : ℕ} {x : ℝ} {a b : ℕ} :
    b ∈ Neighbors N x a ↔
      (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b := by
  classical
  unfold Neighbors
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have hc : (b : ℝ) ≤ (⌈x + 3 * (N : ℝ)⌉₊ : ℝ) :=
      le_trans (le_of_lt h.1.2) (Nat.le_ceil _)
    exact Nat.lt_succ_of_le (by exact_mod_cast hc)

theorem good_le {m r : ℕ} (h : Good m r) : r ≤ m := by
  classical
  obtain ⟨a, b, ha, hb, hm, hi, hd⟩ :=
    h m (Finset.Icc 1 m) (by rfl) (by simp) 1 (by norm_num)
  let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i, hm i⟩
  have ha' : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
  have hc := Fintype.card_le_of_injective a' ha'
  simpa using hc

theorem f3_le (m : ℕ) : f3 m ≤ m := by
  unfold f3
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N A hA hm x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  · intro r hr
    exact good_le hr


#print axioms f3_le
end Erdos650Three
namespace Erdos650Three

def intNeighbors (N X a : ℕ) : Finset ℕ :=
  (Finset.Ioo X (X+3*N)).filter (fun b => a∣b)

theorem hall_all_small (N : ℕ) (A : Finset ℕ) (hA : A⊆Finset.Icc 1 N)
    (hcard : A.card≤9) (x : ℝ) (hx : 1≤x) (S : Finset A) :
    S.card ≤ (S.biUnion fun a => Neighbors N x a.val).card := by
  classical
  let B := S.image Subtype.val
  let X := ⌊x⌋₊
  let G := B.biUnion (intNeighbors N X)
  have hXle : (X : ℝ)≤x := Nat.floor_le (by linarith)
  have hxX : x<(X:ℝ)+1 := Nat.lt_floor_add_one x
  have hBcard : B.card=S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hB : ∀ a∈B, 0<a ∧ a≤N := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have hh := Finset.mem_Icc.mp (hA i.property)
    omega
  have hB9 : B.card≤9 := by
    have hh := Finset.card_le_univ S
    simp only [Fintype.card_coe] at hh
    omega
  have hG : ∀ b∈G, X<b ∧ b<X+3*N := by
    intro b hb
    obtain ⟨a,_,hb⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1
  have hcover : ∀ a∈B, ∀ b, X<b → b<X+3*N → a∣b → b∈G := by
    intro a ha b hb hb' hd
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  have hBG := Erdos650Packing.full_int N X B G hB hB9 hG hcover
  have hsub : G⊆S.biUnion (fun a => Neighbors N x a.val) := by
    intro b hb
    obtain ⟨a,ha,hba⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hbi,hdiv⟩ := Finset.mem_filter.mp hba
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp hbi
    have hlo' : (X:ℝ)+1≤b := by exact_mod_cast (show X+1≤b by omega)
    have hhi' : (b:ℝ)<(X:ℝ)+3*(N:ℝ) := by exact_mod_cast hhi
    exact Finset.mem_biUnion.mpr ⟨i,hi,mem_neighbors.mpr ⟨⟨by linarith,by linarith⟩,hdiv⟩⟩
  have hh := Finset.card_le_card hsub
  omega

theorem f3_eq_small (m : ℕ) (hm : m≤9) : f3 m=m := by
  classical
  apply le_antisymm (f3_le m)
  unfold f3
  apply le_csSup ⟨m,fun r hr => good_le hr⟩
  intro N A hA hcard x hx
  have hh : ∀ S : Finset A, S.card ≤ (S.biUnion (fun a => Neighbors N x a.val)).card :=
    hall_all_small N A hA (hcard ▸ hm) x hx
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hh
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simpa using hcard : Fintype.card A=m)).symm
  refine ⟨fun i => (e i).val,fun i => f (e i),?_,hf.comp e.injective,fun i => (e i).property,?_,?_⟩
  · intro i j he
    exact e.injective (Subtype.ext he)
  · intro i
    exact (mem_neighbors.mp (hmem (e i))).1
  · intro i
    exact (mem_neighbors.mp (hmem (e i))).2

theorem f3_nine : f3 9=9 := f3_eq_small 9 (by decide)
#print axioms hall_all_small
#print axioms f3_eq_small
#print axioms f3_nine
end Erdos650Three
