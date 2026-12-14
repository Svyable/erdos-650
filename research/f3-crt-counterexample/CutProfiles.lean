import OuterSlots
set_option autoImplicit false
namespace FirstFailure
open Finset
variable {o N : ℤ} {D : Pool}

def reflect (o N : ℤ) := -o-3*N

lemma flip_mem {z : ℤ} (hz : z ∈ marks o N D) :
    3*N-z ∈ marks (reflect o N) N D := by
  obtain ⟨d,hd,p,b,v⟩ := mark.mp hz
  refine mark.mpr ⟨d,hd,by omega,by omega,?_⟩
  rw [show reflect o N + (3*N-z) = -(o+z) by unfold reflect; omega]
  obtain ⟨a,e⟩ := v
  exact ⟨-a,by rw [e,Int.mul_neg]⟩

theorem Circuit.flip (h : Circuit o N D) : Circuit (reflect o N) N D := by
  have le (k : ℤ) : (marks k N D).card ≤ (marks (reflect k N) N D).card := by
    apply card_le_card_of_injOn (fun z => 3*N-z)
    · intro z hz
      exact flip_mem hz
    · intro x _ y _ e
      dsimp at e
      omega
  have v := le (reflect o N)
  rw [show reflect (reflect o N) N = o by unfold reflect; omega] at v
  have := le o
  have := h.tight
  exact ⟨h.max_mem,h.bounds,by omega,h.proper⟩

lemma flip_left (o N : ℤ) (D : Pool) :
    (left N (marks (reflect o N) N D)).card ≤ (right N (marks o N D)).card + 1 := by
  have cap := card_insert_le (2*N) (right N (marks o N D))
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun z => 3*N-z)
  · intro z hz
    obtain ⟨m,b⟩ := mem_filter.mp hz
    have t := flip_mem m
    rw [show reflect (reflect o N) N = o by unfold reflect; omega] at t
    change 3*N-z ∈ insert (2*N) (right N (marks o N D))
    by_cases e : 3*N-z = 2*N
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨t,by omega⟩))
  · intro x _ y _ e
    dsimp at e
    omega

lemma Circuit.orientation (h : Circuit o N D) :
    ∃ k, Circuit k N D ∧
      (left N (marks k N D)).card ≤ (right N (marks k N D)).card + 1 := by
  by_cases c : (left N (marks o N D)).card ≤ (right N (marks o N D)).card + 1
  · exact ⟨o,h,c⟩
  have := flip_left o N D
  have r := flip_left (reflect o N) N D
  rw [show reflect (reflect o N) N = o by unfold reflect; omega] at r
  exact ⟨_,h.flip,by omega⟩

lemma bands (N : ℤ) (A : Pool) (np : 0 < N) :
    (left N A).card + (mid N A).card + (right N A).card = A.card := by
  let U := A.filter fun z => N < z
  have one : (left N A).card + U.card = A.card := by
    simpa [left,U,not_le] using card_filter_add_card_filter_not (s := A) (fun z => z ≤ N)
  have two : (mid N A).card + (right N A).card = U.card := by
    have eq : U.filter (fun z => ¬ z ≤ 2*N) = right N A := by
      ext z
      by_cases hz : z ∈ A
      · simp only [U,right,mem_filter,hz,true_and]
        omega
      · simp [U,right,hz]
    have t := card_filter_add_card_filter_not (s := U) (fun z => z ≤ 2*N)
    rw [eq] at t
    simpa only [U,mid,filter_filter] using t
  omega

lemma capacity (B U V : Pool) (c : ℤ)
    (ok : ∀ d ∈ B, lastHit o d c ∈ U ∧ lastHit o d c + d ∈ V) :
    B.card ≤ U.card*V.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun d => (lastHit o d c,lastHit o d c+d))
  · intro d hd
    exact mem_product.mpr (ok d hd)
  · intro d _ e _ eq
    simp only [Prod.mk.injEq] at eq
    omega

def Fits (l m r a : ℕ) : Prop :=
  let q := l+m+r+1
  3+a ≤ l ∧ 3 ≤ r ∧ l ≤ r+1 ∧ a ≤ 1 ∧ q ≤ 16 ∧
    q ≤ l*m ∧ q ≤ m*r+a ∧ q ≤ l*(m-a)+a

def flag (o N : ℤ) : ℕ := if N ∣ o then 1 else 0

theorem Circuit.fits (h : Circuit o N D) (cap : D.card ≤ 16)
    (orient : (left N (marks o N D)).card ≤ (right N (marks o N D)).card+1) :
    let A := marks o N D
    Fits (left N A).card (mid N A).card (right N A).card (flag o N) := by
  let A := marks o N D
  let L := left N A
  let M := mid N A
  let R := right N A
  have sz : L.card + M.card + R.card + 1 = D.card := by
    rw [show L.card + M.card + R.card = A.card from bands N A (h.bounds N h.max_mem).1]
    exact h.tight
  have one : D.card ≤ L.card*M.card := by
    apply capacity (o:=o) D L M N
    intro d hd
    obtain ⟨p,b⟩ := h.bounds d hd
    obtain ⟨u,v,w⟩ := cut o d N p
    exact ⟨mem_filter.mpr ⟨mark.mpr ⟨d,hd,by omega,by omega,u⟩,v⟩,
      mem_filter.mpr ⟨mark.mpr ⟨d,hd,by omega,by omega,(shift u).1⟩,w,by omega⟩⟩
  have two (B : Pool) (sub : B ⊆ D) (safe : N ∈ B → ¬ N ∣ o) : B.card ≤ M.card*R.card := by
    apply capacity (o:=o) B M R (2*N)
    intro d hd
    obtain ⟨p,b⟩ := h.bounds d (sub hd)
    obtain ⟨u,v,w⟩ := cut o d (2*N) p
    have z : lastHit o d (2*N)+d < 3*N := by
      by_contra! a
      have eq : d = N := by omega
      have e : lastHit o d (2*N) = 2*N := by omega
      rw [e,eq] at u
      apply safe (eq ▸ hd)
      have t := Int.dvd_sub u (Int.dvd_mul_left 2 N)
      rwa [Int.add_sub_cancel] at t
    exact ⟨mem_filter.mpr ⟨mark.mpr ⟨d,sub hd,by omega,by omega,u⟩,by omega,v⟩,
      mem_filter.mpr ⟨mark.mpr ⟨d,sub hd,by omega,z,(shift u).1⟩,w⟩⟩
  obtain ⟨hl,hr⟩ := h.outer
  change 3 ≤ L.card at hl
  change 3 ≤ R.card at hr
  change L.card ≤ R.card+1 at orient
  change Fits L.card M.card R.card (flag o N)
  unfold Fits
  dsimp only
  rw [sz]
  unfold flag
  split
  · rename_i an
    have p := (h.bounds N h.max_mem).1
    have a : N ∈ L := mem_filter.mpr
      ⟨mark.mpr ⟨N,h.max_mem,p,by omega,Int.dvd_add an (dvd_refl _)⟩,le_rfl⟩
    have b : 2*N ∈ M := mem_filter.mpr
      ⟨mark.mpr ⟨N,h.max_mem,by omega,by omega,Int.dvd_add an (Int.dvd_mul_left 2 N)⟩,
        by omega,le_rfl⟩
    have more : (right N (marks (reflect o N) N D)).card ≤ (L.erase N).card := by
      apply card_le_card_of_injOn (fun z => 3*N-z)
      · intro z hz
        obtain ⟨u,v⟩ := mem_filter.mp hz
        have t := flip_mem u
        rw [show reflect (reflect o N) N = o by unfold reflect; omega] at t
        change 3*N-z ∈ L.erase N
        exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨t,by omega⟩⟩
      · intro x _ y _ eq
        dsimp at eq
        omega
    have := h.flip.outer.2
    have := card_erase_add_one a
    have := card_erase_add_one h.max_mem
    have := two (D.erase N) (erase_subset _ _) (fun u => (notMem_erase _ _ u).elim)
    have z : (D.erase N).card ≤ L.card*(M.erase (2*N)).card := by
      apply capacity (o:=o) (D.erase N) L (M.erase (2*N)) N
      intro d hd
      obtain ⟨ne,hd'⟩ := mem_erase.mp hd
      obtain ⟨pd,bd⟩ := h.bounds d hd'
      obtain ⟨u,v,w⟩ := cut o d N pd
      exact ⟨mem_filter.mpr ⟨mark.mpr ⟨d,hd',by omega,by omega,u⟩,v⟩,
        mem_erase.mpr ⟨by omega,mem_filter.mpr
          ⟨mark.mpr ⟨d,hd',by omega,by omega,(shift u).1⟩,w,by omega⟩⟩⟩
    rw [card_erase_of_mem b] at z
    exact ⟨by omega,hr,orient,by omega,cap,one,by omega,by omega⟩
  · rename_i an
    have := two D (fun _ a => a) (fun _ => an)
    exact ⟨hl,hr,orient,by omega,cap,one,by omega,by simpa using one⟩
end FirstFailure
#print axioms FirstFailure.Circuit.orientation
#print axioms FirstFailure.Circuit.fits
