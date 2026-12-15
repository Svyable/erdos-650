import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.ModEq

namespace DivisorWindow

def rep (N r a : ℕ) : ℕ :=
  if a = N then 0 else if a = r then (if a+a = N then 0 else N-a) else a

theorem proper_divisor_half {a N : ℕ} (_hp : 0 < a) (h : a < N) (d : a ∣ N) : a+a ≤ N := by
  obtain ⟨k, rfl⟩ := d
  have hk : 2 ≤ k := by
    by_contra! hn
    have := Nat.mul_le_mul_left a (show k ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left a hk
  omega

theorem rep_bounds {N r : ℕ} {A : Set ℕ} (hN : 0<N) (hr : r<N)
    (hA : ∀ a ∈ A, 0<a ∧ a∣N)
    (h0 : r=0 → N∉A)
    {a : ℕ} (ha : a∈A) :
    rep N r a<N ∧ rep N r a≠r ∧ a∣rep N r a := by
  obtain ⟨ap,d⟩ := hA a ha
  have le := Nat.le_of_dvd hN d
  unfold rep
  split
  · next e =>
    exact ⟨hN,fun h => h0 h.symm (e ▸ ha),dvd_zero _⟩
  · next e =>
    split
    · next ar =>
      split
      · exact ⟨hN,by omega,dvd_zero _⟩
      · exact ⟨by omega,by omega,Nat.dvd_sub d (dvd_refl _)⟩
    · exact ⟨by omega,by assumption,dvd_refl _⟩

theorem rep_injective {N r : ℕ} {A : Set ℕ} (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a∣N) (h2 : r+r=N → r∈A → N∉A) :
    Set.InjOn (rep N r) A := by
  intro a ha b hb eq
  obtain ⟨ap,ad⟩ := hA a ha
  obtain ⟨bp,bd⟩ := hA b hb
  have ale := Nat.le_of_dvd hN ad
  have ble := Nat.le_of_dvd hN bd
  have fa : ¬ (a=N ∧ b=r ∧ b+b=N) := by
    rintro ⟨e,f,g⟩
    exact h2 (by omega) (f ▸ hb) (e ▸ ha)
  have fb : ¬ (b=N ∧ a=r ∧ a+a=N) := by
    rintro ⟨e,f,g⟩
    exact h2 (by omega) (f ▸ ha) (e ▸ hb)
  have ah (h : a ≠ N) := proper_divisor_half ap (show a<N by omega) ad
  have bh (h : b ≠ N) := proper_divisor_half bp (show b<N by omega) bd
  by_cases an : a = N <;> by_cases bn : b = N <;>
    (try have ax := ah an) <;> (try have bx := bh bn) <;>
    by_cases ar : a = r <;> by_cases br : b = r <;>
    by_cases aa : a+a = N <;> by_cases bb : b+b = N <;>
    (try exact (fa ⟨an,br,bb⟩).elim) <;>
    (try exact (fb ⟨bn,ar,aa⟩).elim) <;>
    simp only [rep, an,bn,ar,br,aa,bb,if_true,if_false] at eq <;>
    (first | omega | split at eq <;> (first | omega | split at eq <;> omega))

end DivisorWindow
#print axioms DivisorWindow.rep_injective
#print axioms DivisorWindow.rep_bounds

namespace DivisorWindow

def lift (N k u : ℕ) : ℕ :=
  if k%N < u then N*(k/N)+u else N*(k/N+1)+u

theorem lift_mod {N k u : ℕ} (hu : u<N) : lift N k u % N = u := by
  unfold lift
  split <;> simp [Nat.mod_eq_of_lt hu]

theorem lift_span {N k u : ℕ} (hu : u<N) :
    k < lift N k u ∧ lift N k u ≤ k+N := by
  have hk := Nat.mod_add_div k N
  have hr := Nat.mod_lt k (show 0<N by omega)
  unfold lift
  split <;> (try rw [Nat.mul_succ]) <;> omega

theorem lift_span_strict {N k u : ℕ} (hu : u<N) (hn : u ≠ k%N) :
    k < lift N k u ∧ lift N k u < k+N := by
  have hk := Nat.mod_add_div k N
  have hr := Nat.mod_lt k (show 0<N by omega)
  unfold lift
  split <;> (try rw [Nat.mul_succ]) <;> omega

theorem lift_dvd {N k u a : ℕ} (hd : a∣N) (hu : a∣u) :
    a ∣ lift N k u := by
  unfold lift
  split <;> exact Nat.dvd_add (hd.trans (Nat.dvd_mul_right _ _)) hu

theorem lift_injective {N k u v : ℕ} (hu : u<N) (hv : v<N)
    (h : lift N k u = lift N k v) : u = v := by
  have e := congrArg (fun x => x%N) h
  rwa [lift_mod hu,lift_mod hv] at e

def MatchingNat (A : Set ℕ) (N k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ a ∈ A, k < f a ∧ f a < k+N ∧ a ∣ f a

theorem matching_suff {N k : ℕ} {A : Set ℕ} (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a∣N)
    (h0 : k%N=0 → N∉A)
    (h2 : k%N+k%N=N → k%N∈A → N∉A) :
    MatchingNat A N k := by
  let r := k%N
  have hr : r<N := Nat.mod_lt _ hN
  refine ⟨fun a => lift N k (rep N r a), ?_, ?_⟩
  · intro a ha b hb h
    exact rep_injective hN hA h2 ha hb
      (lift_injective (rep_bounds hN hr hA h0 ha).1
        (rep_bounds hN hr hA h0 hb).1 h)
  · intro a ha
    obtain ⟨hu,hn,hd⟩ := rep_bounds hN hr hA h0 ha
    obtain ⟨lo,hi⟩ := lift_span_strict (k := k) hu hn
    exact ⟨lo,hi,lift_dvd (hA a ha).2 hd⟩

end DivisorWindow
#print axioms DivisorWindow.matching_suff

namespace DivisorWindow

theorem no_same_residue {N k b : ℕ} (lo : k<b) (hi : b<k+N) :
    b%N ≠ k%N := by
  intro eq
  have mc : Nat.ModEq N k b := eq.symm
  have dvd := mc.dvd'
  have le := Nat.le_of_dvd (show 0<b-k by omega) dvd
  omega

theorem unique_mod_in_window {N k b c : ℕ}
    (lo : k<b) (hi : b<k+N) (lo' : k<c) (hi' : c<k+N)
    (eq : b%N = c%N) : b=c := by
  rcases lt_trichotomy b c with h|h|h
  · have mc : Nat.ModEq N b c := eq
    have le := Nat.le_of_dvd (show 0<c-b by omega) mc.dvd'
    omega
  · exact h
  · have mc : Nat.ModEq N c b := eq.symm
    have le := Nat.le_of_dvd (show 0<b-c by omega) mc.dvd'
    omega

theorem matching_iff {N k : ℕ} {A : Set ℕ} (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a∣N) :
    MatchingNat A N k ↔
      (k%N=0 → N∉A) ∧ (k%N+k%N=N → k%N∈A → N∉A) := by
  constructor
  · rintro ⟨f,inj,hf⟩
    refine ⟨?_,?_⟩
    · intro hk hn
      obtain ⟨lo,hi,dv⟩ := hf N hn
      exact no_same_residue lo hi ((Nat.dvd_iff_mod_eq_zero.mp dv).trans hk.symm)
    · intro hkr hr hn
      let r := k%N
      have hrp : 0 < r := by dsimp [r]; omega
      have rd : r∣N := (hA r hr).2
      obtain ⟨lo,hi,dv⟩ := hf N hn
      obtain ⟨lr,hir,dvr⟩ := hf r hr
      have rz := (Nat.dvd_mod_iff rd).mpr dvr
      have rem : f r % N = 0 := by
        by_contra! hnz
        have le := Nat.le_of_dvd (show 0<f r%N by omega) rz
        have ne := no_same_residue lr hir
        have sm := Nat.mod_lt (f r) hN
        have bigger : r < f r%N := by change f r%N ≠ r at ne; omega
        have hf2 := proper_divisor_half hrp bigger rz
        change r+r=N at hkr
        omega
      have same := unique_mod_in_window lr hir lo hi
        (rem.trans (Nat.dvd_iff_mod_eq_zero.mp dv).symm)
      have re := inj hr hn same
      change r+r=N at hkr
      omega
  · rintro ⟨h0,h2⟩
    exact matching_suff hN hA h0 h2

end DivisorWindow
#print axioms DivisorWindow.matching_iff

namespace DivisorWindow

def MatchingReal (A : Set ℕ) (N : ℕ) (x : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ a ∈ A, x < (f a : ℝ) ∧ (f a : ℝ) < x+N ∧ a ∣ f a

theorem matchingReal_nat (A : Set ℕ) (N k : ℕ) :
    MatchingReal A N (k : ℝ) ↔ MatchingNat A N k := by
  constructor
  · rintro ⟨f,inj,h⟩
    refine ⟨f,inj,?_⟩
    intro a ha
    obtain ⟨lo,hi,dv⟩ := h a ha
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi,dv⟩
  · rintro ⟨f,inj,h⟩
    refine ⟨f,inj,?_⟩
    intro a ha
    obtain ⟨lo,hi,dv⟩ := h a ha
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi,dv⟩

theorem matchingReal_noninteger {N : ℕ} {x : ℝ} {A : Set ℕ}
    (hN : 0<N) (hx : (⌊x⌋₊ : ℝ) < x) (hA : ∀ a ∈ A, 0<a ∧ a∣N) :
    MatchingReal A N x := by
  let k := ⌊x⌋₊
  refine ⟨fun a => lift N k (a%N), ?_, ?_⟩
  · intro a ha b hb h
    have eq := lift_injective (Nat.mod_lt a hN) (Nat.mod_lt b hN) h
    obtain ⟨ap, ad⟩ := hA a ha
    obtain ⟨bp, bd⟩ := hA b hb
    have al := Nat.le_of_dvd hN ad
    have bl := Nat.le_of_dvd hN bd
    rcases eq_or_lt_of_le al with rfl|al <;>
    rcases eq_or_lt_of_le bl with h|bl
    · exact h.symm
    · rw [Nat.mod_self,Nat.mod_eq_of_lt bl] at eq
      omega
    · subst b
      rw [Nat.mod_eq_of_lt al,Nat.mod_self] at eq
      omega
    · simpa only [Nat.mod_eq_of_lt al,Nat.mod_eq_of_lt bl] using eq
  · intro a ha
    obtain ⟨_, ad⟩ := hA a ha
    obtain ⟨lo,hi⟩ := lift_span (k := k) (Nat.mod_lt a hN)
    have lo' : (k : ℝ)+1 ≤ (lift N k (a%N) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt lo
    have hi' : (lift N k (a%N) : ℝ) ≤ (k : ℝ)+N := by exact_mod_cast hi
    exact ⟨(Nat.lt_floor_add_one x).trans_le lo',
      hi'.trans_lt (add_lt_add_left hx _),lift_dvd ad ((Nat.dvd_mod_iff ad).mpr (dvd_refl a))⟩

theorem matchingReal_iff {N : ℕ} {x : ℝ} {A : Set ℕ}
    (hN : 0<N) (hx : 0≤x) (hA : ∀ a ∈ A, 0<a ∧ a∣N) :
    MatchingReal A N x ↔
      ((⌊x⌋₊ : ℝ) = x →
        (⌊x⌋₊%N=0 → N∉A) ∧
        (⌊x⌋₊%N+⌊x⌋₊%N=N → ⌊x⌋₊%N∈A → N∉A)) := by
  by_cases h : (⌊x⌋₊ : ℝ) = x
  · simp only [h, true_implies]
    have eq := matchingReal_nat A N ⌊x⌋₊
    rw [h] at eq
    exact eq.trans (matching_iff hN hA)
  · have hv : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx) h
    exact ⟨fun _ eq => (h eq).elim, fun _ => matchingReal_noninteger hN hv hA⟩

theorem at_most_one_loss {N : ℕ} {x : ℝ} {A : Finset ℕ}
    (hN : 0<N) (hx : 0≤x) (hA : ∀ a ∈ A, 0<a ∧ a∣N) :
    ∃ B : Finset ℕ, B ⊆ A ∧ A.card - 1 ≤ B.card ∧ MatchingReal (B : Set ℕ) N x := by
  let B := A.erase N
  refine ⟨B,Finset.erase_subset _ _,?_,?_⟩
  · unfold B
    by_cases h : N∈A
    · rw [Finset.card_erase_of_mem h]
    · rw [Finset.erase_eq_of_notMem h]
      omega
  · have no : N∉(B : Set ℕ) := by simp [B]
    have div : ∀ a ∈ (B : Set ℕ), 0<a ∧ a∣N := fun a h =>
      hA a (Finset.mem_of_mem_erase h)
    exact (matchingReal_iff hN hx div).mpr (fun _ => ⟨fun _ => no,fun _ _ => no⟩)

end DivisorWindow
#print axioms DivisorWindow.matchingReal_iff
#print axioms DivisorWindow.at_most_one_loss

namespace DivisorWindow

def Obstruction (A : Set ℕ) (N : ℕ) (x : ℝ) : Prop :=
  (⌊x⌋₊ : ℝ) = x ∧ N ∈ A ∧
    (⌊x⌋₊%N = 0 ∨ (⌊x⌋₊%N + ⌊x⌋₊%N = N ∧ ⌊x⌋₊%N ∈ A))

theorem no_obstruction_iff {A : Set ℕ} {N : ℕ} {x : ℝ}
    (hN : 0<N) (hx : 0≤x) (hA : ∀ a ∈ A, 0<a ∧ a∣N) :
    MatchingReal A N x ↔ ¬ Obstruction A N x := by
  rw [matchingReal_iff hN hx hA,Obstruction]
  tauto

theorem exact_matching_rank {N : ℕ} {x : ℝ} {A : Finset ℕ}
    (hN : 0<N) (hx : 0≤x) (hA : ∀ a ∈ A, 0<a ∧ a∣N)
    [Decidable (Obstruction (A : Set ℕ) N x)] :
    let r := if Obstruction (A : Set ℕ) N x then A.card-1 else A.card
    (∃ B : Finset ℕ, B ⊆ A ∧ B.card = r ∧ MatchingReal (B : Set ℕ) N x) ∧
    ∀ B : Finset ℕ, B ⊆ A → MatchingReal (B : Set ℕ) N x → B.card ≤ r := by
  have hiff := no_obstruction_iff hN hx
    (show ∀ a ∈ (A : Set ℕ), 0<a ∧ a∣N from hA)
  dsimp only
  by_cases hb : Obstruction (A : Set ℕ) N x
  · rw [if_pos hb]
    have hn : ¬ MatchingReal (A : Set ℕ) N x := fun h => (hiff.mp h) hb
    have upper (B : Finset ℕ) (sub : B ⊆ A) (good : MatchingReal (B : Set ℕ) N x) :
        B.card ≤ A.card-1 := by
      have lt : B.card < A.card := by
        by_contra! le
        have e := Finset.eq_of_subset_of_card_le sub le
        exact hn (e ▸ good)
      omega
    obtain ⟨B,sub,lo,good⟩ := at_most_one_loss hN hx hA
    exact ⟨⟨B,sub,Nat.le_antisymm (upper B sub good) lo,good⟩,upper⟩
  · rw [if_neg hb]
    refine ⟨⟨A,Finset.Subset.refl _,rfl,hiff.mpr hb⟩,?_⟩
    exact fun B sub _ => Finset.card_le_card sub

end DivisorWindow
#print axioms DivisorWindow.no_obstruction_iff
#print axioms DivisorWindow.exact_matching_rank
