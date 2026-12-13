import PacketAdapter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650Twelve.Thirteen

/-- Consecutive multiples occupy at least one distinct rank per step.
This justifies a coordinate-free bound on the menu length and the
index pruning in the unbounded linear-arithmetic model. -/
theorem progression_rank_distance {S G : Finset ℤ} {k N a u : ℤ}
    (h : Window S G k N) (ha : a∈S) (hd : a∣u) (hlo : k<u)
    (n : ℕ) (hhi : u+(n:ℤ)*a<k+3*N) :
    rankOf G u+n≤rankOf G (u+(n:ℤ)*a) := by
  have ha0 := (h.labels a ha).1
  induction n with
  | zero => simp
  | succ n ih =>
    let w := u+(n:ℤ)*a
    have hs : u+((n+1:ℕ):ℤ)*a=w+a := by
      dsimp [w]
      push_cast
      ring
    rw [Nat.succ_eq_add_one,hs] at hhi ⊢
    have hnon : 0≤(n:ℤ)*a := mul_nonneg (by positivity) ha0.le
    have hwlo : k<w := by dsimp [w]; omega
    have hwhi : w<k+3*N := by omega
    have hdw : a∣w := Int.dvd_add hd (Int.dvd_mul_left _ _)
    have hwG := h.multiples a ha w hwlo hwhi hdw
    have hrank := rankOf_lt_rankOf hwG (show w<w+a by omega)
    have hprev := ih (show u+(n:ℤ)*a<k+3*N from hwhi)
    change rankOf G u+n≤rankOf G w at hprev
    omega

/-- Same-label displacement is a nonnegative number of gap steps,
bounded by the rank difference between the two actual marks. -/
theorem same_label_rank {S G : Finset ℤ} {k N a u v : ℤ}
    (h : Window S G k N) (ha : a∈S) (hu : u∈G) (hv : v∈G)
    (hdu : a∣u) (hdv : a∣v) (hle : u≤v) :
    ∃ n : ℕ, v=u+(n:ℤ)*a ∧ rankOf G u+n≤rankOf G v := by
  have ha0 := (h.labels a ha).1
  obtain ⟨j,hj⟩ := Int.dvd_sub hdv hdu
  have hj0 : 0≤j := by
    by_contra! hneg
    have hh := mul_neg_of_pos_of_neg ha0 hneg
    omega
  let n := j.toNat
  have hn : (n:ℤ)=j := Int.toNat_of_nonneg hj0
  have he : v=u+(n:ℤ)*a := by
    rw [hn,mul_comm j a]
    omega
  refine ⟨n,he,?_⟩
  have hh := progression_rank_distance h ha hdu (h.interior u hu).1 n
    (by rw [←he]; exact (h.interior v hv).2)
  rwa [←he] at hh

def firstLower (k N a : ℤ) : ℤ := k+N-(k+N)%a
def firstUpper (k N a : ℤ) : ℤ := firstLower k N a+a

/-- Every label crosses the first cut, INCLUDING the aligned label N.
No exception or asymmetric strict-slot replacement is necessary. -/
theorem full_first_cut {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (ha : a∈S) :
    let u := firstLower k N a
    let v := firstUpper k N a
    u∈G ∧ v∈G ∧ a∣u ∧ a∣v ∧ u≤k+N ∧ k+N<v ∧ v≤k+2*N ∧ v-u=a := by
  obtain ⟨ha0,haN⟩ := h.labels a ha
  have h0 := Int.emod_nonneg (k+N) (by omega : a≠0)
  have h1 := Int.emod_lt_of_pos (k+N) ha0
  let u := firstLower k N a
  let v := firstUpper k N a
  have hu : u=k+N-(k+N)%a := rfl
  have hv : v=u+a := rfl
  have hdu : a∣u := ⟨(k+N)/a,by
    rw [hu]
    have hh := Int.emod_add_mul_ediv (k+N) a
    omega⟩
  have hdv : a∣v := by rw [hv]; exact Int.dvd_add hdu (dvd_refl a)
  exact ⟨h.multiples a ha u (by omega) (by omega) hdu,
    h.multiples a ha v (by omega) (by omega) hdv,hdu,hdv,
    by omega,by omega,by omega,by omega⟩

theorem rank_before_cut {G : Finset ℤ} {u c : ℤ}
    (hu : u∈G) (huc : u≤c) :
    rankOf G u < (G.filter (fun z => z≤c)).card := by
  unfold rankOf
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz
    obtain ⟨hzG,hzu⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzG,by omega⟩
  · intro he
    have hu' : u∈G.filter (fun z => z≤c) := Finset.mem_filter.mpr ⟨hu,huc⟩
    rw [←he] at hu'
    exact lt_irrefl _ (Finset.mem_filter.mp hu').2

theorem rank_after_cut {G : Finset ℤ} {u c : ℤ}
    (hcu : c<u) :
    (G.filter (fun z => z≤c)).card≤rankOf G u := by
  unfold rankOf
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzG,hzc⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzG,by omega⟩

def firstRankEdges (S G : Finset ℤ) (k N : ℤ) : Finset (ℕ×ℕ) :=
  S.image (fun a => (rankOf G (firstLower k N a),rankOf G (firstUpper k N a)))

/-- One selected first-cut rank edge per distinct actual label; both
regular and aligned windows use the same rank model. -/
theorem first_rank_edges_card {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) :
    (firstRankEdges S G k N).card=S.card := by
  unfold firstRankEdges
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  obtain ⟨hau,hav,_,_,_,_,_,hag⟩ := full_first_cut h ha
  obtain ⟨hbu,hbv,_,_,_,_,_,hbg⟩ := full_first_cut h hb
  have hu := eq_of_rankOf_eq hau hbu (congrArg Prod.fst he)
  have hv := eq_of_rankOf_eq hav hbv (congrArg Prod.snd he)
  change firstUpper k N a-firstLower k N a=a at hag
  change firstUpper k N b-firstLower k N b=b at hbg
  omega

theorem first_rank_edge_bounds {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) {e : ℕ×ℕ} (he : e∈firstRankEdges S G k N) :
    let l := (G.filter (fun z => z≤k+N)).card
    let lm := (G.filter (fun z => z≤k+2*N)).card
    e.1<l ∧ l≤e.2 ∧ e.2<lm ∧ e.2<G.card := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hu,hv,_,_,huc,hcv,hv2,_⟩ := full_first_cut h ha
  exact ⟨rank_before_cut hu huc,rank_after_cut hcv,
    rank_before_cut hv hv2,rankOf_lt hv⟩

/-- Every actual owner of a mark is on the predecessor or successor
side of its selected first-cut edge, at an index-compatible step. -/
theorem owner_rank_menu {S G : Finset ℤ} {k N a z : ℤ}
    (h : Window S G k N) (ha : a∈S) (hz : z∈G) (hdz : a∣z) :
    ∃ n : ℕ,
      (z=firstLower k N a-(n:ℤ)*a ∧
        rankOf G z+n≤rankOf G (firstLower k N a)) ∨
      (z=firstUpper k N a+(n:ℤ)*a ∧
        rankOf G (firstUpper k N a)+n≤rankOf G z) := by
  obtain ⟨hu,hv,hdu,hdv,_,_,_,hgap⟩ := full_first_cut h ha
  change firstUpper k N a-firstLower k N a=a at hgap
  by_cases hzle : z≤firstLower k N a
  · obtain ⟨n,he,hr⟩ := same_label_rank h ha hz hu hdz hdu hzle
    exact ⟨n,Or.inl ⟨by omega,hr⟩⟩
  · have hdiv : a∣z-firstLower k N a := Int.dvd_sub hdz hdu
    have hle := Int.le_of_dvd (by omega : 0<z-firstLower k N a) hdiv
    have hvle : firstUpper k N a≤z := by omega
    obtain ⟨n,he,hr⟩ := same_label_rank h ha hv hz hdv hdz hvle
    exact ⟨n,Or.inr ⟨he,hr⟩⟩

noncomputable def retained (S G : Finset ℤ) (a : ℤ) : Finset ℤ := by
  classical
  exact G.filter (fun z => ∃ b∈S.erase a,b∣z)

/-- Minimal Hall deficiency forces every actual mark to have at least two
distinct owners, exactly the load-bearing extra condition in the solver. -/
theorem double_owner_of_minimal {S G : Finset ℤ}
    (hcover : ∀ z∈G,∃ a∈S,a∣z) (hdef : G.card<S.card)
    (herase : ∀ a∈S,(S.erase a).card≤(retained S G a).card)
    {z : ℤ} (hz : z∈G) :
    ∃ a∈S,∃ b∈S,a≠b ∧ a∣z ∧ b∣z := by
  classical
  obtain ⟨a,ha,hda⟩ := hcover z hz
  have hm := herase a ha
  rw [Finset.card_erase_of_mem ha] at hm
  have he : retained S G a=G := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by omega)
  have hz' : z∈retained S G a := by rw [he]; exact hz
  obtain ⟨b,hb,hdb⟩ := (Finset.mem_filter.mp hz').2
  obtain ⟨hne,hbS⟩ := Finset.mem_erase.mp hb
  exact ⟨a,ha,b,hbS,hne.symm,hda,hdb⟩

#print axioms progression_rank_distance
#print axioms same_label_rank
#print axioms full_first_cut
#print axioms rank_before_cut
#print axioms rank_after_cut
#print axioms first_rank_edges_card
#print axioms first_rank_edge_bounds
#print axioms owner_rank_menu
#print axioms double_owner_of_minimal

end Erdos650Twelve.Thirteen
