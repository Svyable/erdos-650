import PacketClosure

/-! A 16-on-15 obstruction to proving coverage with width-free rules.
The entries are ranks. These are not labels or multiples in a window. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
namespace PacketSixteen
open Finset

def sample : Family :=
  {⟨4,8,11,4,8,11⟩,
   ⟨4,9,12,4,9,12⟩,
   ⟨4,7,10,4,7,10⟩,
   ⟨3,7,11,3,7,11⟩,
   ⟨4,6,8,8,9,11⟩,
   ⟨3,5,8,5,8,10⟩,
   ⟨3,9,13,3,9,13⟩,
   ⟨2,8,12,2,8,12⟩,
   ⟨2,5,10,2,5,10⟩,
   ⟨2,9,14,2,9,14⟩,
   ⟨1,8,13,1,8,13⟩,
   ⟨1,7,12,1,7,12⟩,
   ⟨1,5,11,1,5,11⟩,
   ⟨0,7,14,0,7,14⟩,
   ⟨0,6,13,0,6,13⟩,
   ⟨0,5,12,0,5,12⟩}

def pos (i : ℕ) : ℤ :=
  [0,6,8,12,14,16,17,19,20,23,24,26,32,34,38][i]?.getD 0

lemma inc {i j : ℕ} (l : i < j) (h : j < 15) : pos i < pos j := by
  have all : ∀ a b : Fin 15, a.val < b.val → pos a.val < pos b.val := by decide +kernel
  exact all ⟨i,by omega⟩ ⟨j,h⟩ l

lemma fits_sample : ∀ b ∈ sample, Shape 15 5 10 false b ∧ b.s ≤ b.t ∧
    pos b.u-pos b.i=pos b.t-pos b.u ∧ pos b.u-pos b.i=pos b.v-pos b.s ∧
    pos b.u-pos b.i=pos b.j-pos b.v := by
  unfold Shape
  decide +kernel

lemma distinct_sample : ∀ b ∈ sample, ∀ c ∈ sample,
    pos b.u-pos b.i=pos c.u-pos c.i → b=c := by decide +kernel

lemma sample_ap {i t j : ℕ} (r : Triple sample i t j) :
    i < t ∧ t < j ∧ j < 15 ∧ pos i + pos j = 2*pos t := by
  obtain ⟨b,hb,e⟩ := r
  obtain ⟨⟨_,_,_,_,_,_,_,s⟩,_,_,_,_⟩ := fits_sample b hb
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases s with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_,_,_,_⟩ <;> omega

theorem sample_search : Search 15 5 10 false 16 sample := by
  refine ⟨by decide +kernel,?_,?_,fun b hb => (fits_sample b hb).1,?_⟩
  · intro b hb d hd e f
    exact distinct_sample b hb d hd (by rw [e,f])
  · intro b hb d hd e f
    have g := (fits_sample b hb).2.2.2.2
    have h := (fits_sample d hd).2.2.2.2
    exact distinct_sample b hb d hd (by rw [g,h,e,f])
  intro i t j a b c p q
  obtain ⟨_,_,_,_⟩ := sample_ap p
  obtain ⟨_,_,_,_⟩ := sample_ap q
  have le (u v : ℕ) (e : u ≤ v) (r : v < 15) : pos u ≤ pos v := by
    rcases e.eq_or_lt with h|h
    · rw [h]
    exact (inc h r).le
  constructor
  · intro l r
    have := le i a l (by omega)
    have := le j c r (by omega)
    by_contra! f
    have := inc f (by omega)
    omega
  · intro l r g
    subst b
    have := le i a l (by omega)
    have := le j c r (by omega)
    constructor
    · by_contra! bad
      have := inc (show i < a by omega) (by omega)
      omega
    · by_contra! bad
      have := inc (show j < c by omega) (by omega)
      omega

lemma sample_eq {i j a b : ℕ} (e : Equal sample i j a b) :
    pos j - pos i = pos b - pos a := by
  induction e with
  | ap t => have := sample_ap t; omega
  | paired hb => exact (fits_sample _ hb).2.2.2.2
  | fourth hb lt => have := (fits_sample _ hb).2.1; omega
  | _ => omega

inductive GapOnly (n : ℕ) (S : Family) : Prop where
  | nested {i j a b} : Equal S i j a b → a ≤ i → j ≤ b → (a < i ∨ j < b) →
      i < j → b < n → GapOnly n S
  | left {i j a b} : Equal S i j a b → First S i j → First S a b →
      (i,j) ≠ (a,b) → GapOnly n S
  | right {i j a b} : Equal S i j a b → Last S i j → Last S a b →
      (i,j) ≠ (a,b) → GapOnly n S


theorem sample_no_gap_only : ¬ GapOnly 15 sample := by
  intro h
  cases h with
  | @nested i j a b eq l r ne ij bn =>
    have := sample_eq eq
    rcases l.eq_or_lt with l|l <;> rcases r.eq_or_lt with r|r
    · omega
    · subst a
      have := inc r bn
      omega
    · subst b
      have := inc l (by omega)
      omega
    · have := inc l (by omega)
      have := inc r bn
      omega
  | left eq f g ne =>
    obtain ⟨b,hb,rfl,rfl⟩ := f
    obtain ⟨c,hc,rfl,rfl⟩ := g
    exact ne (by rw [distinct_sample b hb c hc (sample_eq eq)])
  | right eq f g ne =>
    obtain ⟨b,hb,rfl,rfl⟩ := f
    obtain ⟨c,hc,rfl,rfl⟩ := g
    have e := sample_eq eq
    rw [← (fits_sample b hb).2.2.2.2,← (fits_sample c hc).2.2.2.2] at e
    exact ne (by rw [distinct_sample b hb c hc e])

theorem width_separation :
    Search 15 5 10 false 16 sample ∧ ¬ GapOnly 15 sample ∧ Clash 15 sample :=
  ⟨sample_search,sample_no_gap_only,control_core (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

end PacketSixteen
#print axioms PacketSixteen.width_separation
