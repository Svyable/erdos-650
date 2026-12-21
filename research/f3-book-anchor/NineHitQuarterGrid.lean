import Lean

set_option autoImplicit false

namespace Erdos650NineHit

/-- If a step is not on the half grid, consecutive positions cannot
both be on the half grid. -/
private theorem off_two {f a g : Int} (h : ¬ f ∣ 2*g) :
    (¬ f ∣ 2*a) ∨ (¬ f ∣ 2*(a+g)) := by
  by_cases ha : f ∣ 2*a
  · right
    intro hb
    have hdiff := Int.dvd_sub hb ha
    apply h
    simpa only [show 2*(a+g)-2*a = 2*g by omega] using hdiff
  · exact Or.inl ha

/-- Without quarter-grid commensurability, every three consecutive hits
contain two points outside the half grid. -/
theorem quarter_off_three {f a g : Int} (h : ¬ f ∣ 4*g) :
    ((¬ f ∣ 2*a) ∧ (¬ f ∣ 2*(a+g))) ∨
    ((¬ f ∣ 2*a) ∧ (¬ f ∣ 2*(a+2*g))) ∨
    ((¬ f ∣ 2*(a+g)) ∧ (¬ f ∣ 2*(a+2*g))) := by
  have hn : ¬ f ∣ 2*g := by
    intro hh
    have ht := Int.dvd_add hh hh
    apply h
    simpa only [show 2*g+2*g=4*g by omega] using ht
  have h01 := off_two (a := a) hn
  have h12 := off_two (a := a+g) hn
  rw [show a+g+g=a+2*g by omega] at h12
  have h02 : (¬ f ∣ 2*a) ∨ (¬ f ∣ 2*(a+2*g)) := by
    by_cases ha : f ∣ 2*a
    · right
      intro hb
      have hd := Int.dvd_sub hb ha
      apply h
      simpa only [show 2*(a+2*g)-2*a = 4*g by omega] using hd
    · exact Or.inl ha
  rcases h01 with h0 | h1
  · rcases h12 with h1 | h2
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr (Or.inl ⟨h0,h2⟩)
  · rcases h02 with h0 | h2
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr (Or.inr ⟨h1,h2⟩)

private theorem no_four_off_half {E : List Int} {f u v w : Int}
    (hE : E.length ≤ 6)
    (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (huv : u < v) (hvw : v < w)
    (hu2 : f ∣ 2*u) (hv2 : f ∣ 2*v) (hw2 : f ∣ 2*w)
    (B : List Int) (hB : B.length = 4) (hnd : B.Nodup)
    (hsub : B ⊆ E) (hoff : ∀ z ∈ B, ¬ f ∣ 2*z) : False := by
  have hhalf : ([u,v,w] : List Int).Nodup := by simp <;> omega
  have hn : ([u,v,w] ++ B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hhalf, hnd, ?_⟩
    intro a ha b hb eq
    subst b
    have hd : f ∣ 2*a := by
      simp at ha
      rcases ha with he | he | he <;> subst a <;> assumption
    exact hoff a hb hd
  have hsub' : [u,v,w] ++ B ⊆ E := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · simp at hz
      rcases hz with he | he | he <;> subst z <;> assumption
    · exact hsub hz
  have hlen := hn.length_le_of_subset hsub'
  simp [hB] at hlen
  omega

private theorem four_of_half {f z : Int} (hz : f ∣ 2*z) : f ∣ 4*z := by
  simpa only [show 2*z+2*z=4*z by omega] using Int.dvd_add hz hz

/-- Saturation in a budget of six exterior marks: three distinct half-grid
exterior hits and six consecutive hits at a non-half-grid step force every
exterior mark into the quarter grid. The premises use only actual
membership, with no assumption about unlisted hits. -/
theorem quarter_grid_saturation {E : List Int} {f a g u v w : Int}
    (hE : E.length ≤ 6) (hg : 0 < g) (hn : ¬ f ∣ 2*g) (ha : g ∣ a)
    (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (huv : u < v) (hvw : v < w)
    (hu2 : f ∣ 2*u) (hv2 : f ∣ 2*v) (hw2 : f ∣ 2*w)
    (hrow : ∀ i : Fin 6, ¬ f ∣ 2*(a+(i.val : Int)*g) →
      a+(i.val : Int)*g ∈ E) :
    (f ∣ 4*g) ∧ ∀ z ∈ E, f ∣ 4*z := by
  have hmem (i : Nat) (hi : i < 6) (ho : ¬ f ∣ 2*(a+(i : Int)*g)) :
      a+(i : Int)*g ∈ E := hrow ⟨i,hi⟩ ho
  have hmono {i j : Nat} (hij : i < j) :
      a+(i : Int)*g < a+(j : Int)*g := by
    have hh := Int.mul_lt_mul_of_pos_right (show (i : Int) < j by omega) hg
    omega
  have block4 (i j k l : Nat) (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < 6)
      (hi : ¬ f ∣ 2*(a+(i : Int)*g)) (hj : ¬ f ∣ 2*(a+(j : Int)*g))
      (hk : ¬ f ∣ 2*(a+(k : Int)*g)) (hl' : ¬ f ∣ 2*(a+(l : Int)*g)) : False := by
    let B := [a+(i : Int)*g, a+(j : Int)*g, a+(k : Int)*g, a+(l : Int)*g]
    have hi' := hmono hij
    have hj' := hmono hjk
    have hk' := hmono hkl
    apply no_four_off_half hE hu hv hw huv hvw hu2 hv2 hw2 B rfl
    · simp [B] <;> omega
    · intro z hz
      simp [B] at hz
      rcases hz with he | he | he | he <;> subst z <;> (apply hmem <;> first | omega | assumption)
    · intro z hz
      simp [B] at hz
      rcases hz with he | he | he | he <;> subst z <;> assumption
  have hlong : f ∣ 4*g := by
    by_cases hh : f ∣ 4*g
    · exact hh
    · exfalso
      have hL := quarter_off_three (a := a) hh
      have hR := quarter_off_three (a := a+3*g) hh
      rw [show a+3*g+g=a+4*g by omega, show a+3*g+2*g=a+5*g by omega] at hR
      rcases hL with ⟨h0,h1⟩ | ⟨h0,h2⟩ | ⟨h1,h2⟩ <;>
        rcases hR with ⟨h3,h4⟩ | ⟨h3,h5⟩ | ⟨h4,h5⟩
      · exact block4 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h0) (by simpa using h1) (by simpa using h3) (by simpa using h4)
      · exact block4 0 1 3 5 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h0) (by simpa using h1) (by simpa using h3) (by simpa using h5)
      · exact block4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h0) (by simpa using h1) (by simpa using h4) (by simpa using h5)
      · exact block4 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h0) (by simpa using h2) (by simpa using h3) (by simpa using h4)
      · exact block4 0 2 3 5 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h0) (by simpa using h2) (by simpa using h3) (by simpa using h5)
      · exact block4 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h0) (by simpa using h2) (by simpa using h4) (by simpa using h5)
      · exact block4 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
      · exact block4 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h5)
      · exact block4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
          (by simpa using h1) (by simpa using h2) (by simpa using h4) (by simpa using h5)
  have pick (i : Nat) : ∃ j : Nat, i ≤ j ∧ j ≤ i+1 ∧ ¬ f ∣ 2*(a+(j : Int)*g) := by
    rcases off_two (a := a+(i : Int)*g) hn with hh | hh
    · exact ⟨i,by omega,by omega,hh⟩
    · refine ⟨i+1,by omega,by omega,?_⟩
      rwa [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, ← Int.add_assoc]
  obtain ⟨i,hi0,hi1,hi⟩ := pick 0
  obtain ⟨j,hj0,hj1,hj⟩ := pick 2
  obtain ⟨k,hk0,hk1,hk⟩ := pick 4
  have h1 := hmono (show i < j by omega)
  have h2 := hmono (show j < k by omega)
  have hgrid (n : Nat) : f ∣ 4*(a+(n : Int)*g) := by
    obtain ⟨b,hb⟩ := ha
    refine Int.dvd_trans hlong (show 4*g ∣ 4*(a+(n : Int)*g) from ?_)
    refine ⟨b+(n : Int), ?_⟩
    rw [hb, Int.mul_comm (n : Int) g, ← Int.mul_add, ← Int.mul_assoc]
  refine ⟨hlong, ?_⟩
  intro z hz
  by_cases hz4 : f ∣ 4*z
  · exact hz4
  · exfalso
    let B := [a+(i : Int)*g, a+(j : Int)*g, a+(k : Int)*g, z]
    have n1 : a+(i : Int)*g ≠ z := fun e => hz4 (e ▸ hgrid i)
    have n2 : a+(j : Int)*g ≠ z := fun e => hz4 (e ▸ hgrid j)
    have n3 : a+(k : Int)*g ≠ z := fun e => hz4 (e ▸ hgrid k)
    apply no_four_off_half hE hu hv hw huv hvw hu2 hv2 hw2 B rfl
    · simp [B, n1, n2, n3] <;> omega
    · intro t ht
      simp [B] at ht
      rcases ht with he | he | he | he
      · subst t; exact hmem i (by omega) hi
      · subst t; exact hmem j (by omega) hj
      · subst t; exact hmem k (by omega) hk
      · subst t; exact hz
    · intro t ht
      simp [B] at ht
      rcases ht with he | he | he | he
      · subst t; exact hi
      · subst t; exact hj
      · subst t; exact hk
      · subst t; exact fun hh => hz4 (four_of_half hh)


/-- The step 3f/2 pays three half-grid exterior marks as soon as it
has six consecutive hits. -/
theorem three_half_grid_marks {E : List Int} {f t a : Int}
    (hf : 0 < f) (heq : 2*t = 3*f) (ha : t ∣ a)
    (hrow : ∀ i : Fin 6, f ∣ a+(i.val : Int)*t ∨ a+(i.val : Int)*t ∈ E) :
    ∃ u v w, u ∈ E ∧ v ∈ E ∧ w ∈ E ∧ u < v ∧ v < w ∧
      f ∣ 2*u ∧ f ∣ 2*v ∧ f ∣ 2*w := by
  have ht : 0 < t := by omega
  have ht2 : f ∣ 2*t := ⟨3, by omega⟩
  have hnot : ¬ f ∣ t := by
    rintro ⟨k,hk⟩
    by_cases h : k ≤ 1
    · have hn := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ f by omega)
      rw [Int.mul_one, ← hk] at hn
      omega
    · have hn := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (show 0 ≤ f by omega)
      rw [← hk] at hn
      omega
  have h2 (i : Nat) : f ∣ 2*(a+(i : Int)*t) := by
    obtain ⟨k,hk⟩ := ha
    apply Int.dvd_trans ht2
    refine ⟨k + (i : Int), ?_⟩
    rw [hk, Int.mul_comm (i : Int) t, ← Int.mul_add, ← Int.mul_assoc]
  have hm (i : Nat) (hi : i < 6) (h : ¬ f ∣ a+(i : Int)*t) :
      a+(i : Int)*t ∈ E := (hrow ⟨i,hi⟩).resolve_left h
  have shift {z : Int} (hz : ¬ f ∣ z) : ¬ f ∣ z+2*t := by
    intro hh
    have hdiff := Int.dvd_sub hh ht2
    apply hz
    simpa only [show z+2*t-2*t=z by omega] using hdiff
  by_cases h : f ∣ a
  · have h1 : ¬ f ∣ a+t := by
      intro hh
      apply hnot
      simpa only [show a+t-a=t by omega] using Int.dvd_sub hh h
    have h3 : ¬ f ∣ a+3*t := by
      simpa only [show a+t+2*t=a+3*t by omega] using shift h1
    have h5 : ¬ f ∣ a+5*t := by
      simpa only [show a+3*t+2*t=a+5*t by omega] using shift h3
    refine ⟨a+t,a+3*t,a+5*t,?_,?_,?_,by omega,by omega,?_,?_,?_⟩
    · simpa using hm 1 (by decide) (by simpa using h1)
    · exact hm 3 (by decide) h3
    · exact hm 5 (by decide) h5
    · simpa using h2 1
    · exact h2 3
    · exact h2 5
  · have h2' := shift h
    have h4 : ¬ f ∣ a+4*t := by
      simpa only [show a+2*t+2*t=a+4*t by omega] using shift h2'
    refine ⟨a,a+2*t,a+4*t,?_,?_,?_,by omega,by omega,?_,?_,?_⟩
    · simpa using hm 0 (by decide) (by simpa using h)
    · exact hm 2 (by decide) h2'
    · exact hm 4 (by decide) h4
    · simpa using h2 0
    · exact h2 2
    · exact h2 4

/-- No more than thirteen distinct positive steps lie on the quarter grid
at the nine-hit width. The proof injects into the quotient indices 1–13. -/
theorem quarter_grid_step_cap {steps : List Int} {f N : Int}
    (hf : 0 < f) (hwidth : 3*N ≤ 10*f) (hnd : steps.Nodup)
    (hsteps : ∀ d ∈ steps, 0 < d ∧ d ≤ N ∧ f ∣ 4*d) :
    steps.length ≤ 13 := by
  let code := fun d : Int => ((4*d)/f).toNat - 1
  have hk {d : Int} (hd : d ∈ steps) :
      ∃ k : Int, 1 ≤ k ∧ k ≤ 13 ∧ 4*d = f*k ∧ code d = k.toNat-1 := by
    obtain ⟨hpos,hupper,k,hk⟩ := hsteps d hd
    have hklo : 1 ≤ k := by
      by_cases h : 1 ≤ k
      · exact h
      · have hh := Int.mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) (show 0 ≤ f by omega)
        rw [Int.mul_zero, ← hk] at hh
        omega
    have hkhi : k ≤ 13 := by
      by_cases h : k ≤ 13
      · exact h
      · have hh := Int.mul_le_mul_of_nonneg_left (show 14 ≤ k by omega) (show 0 ≤ f by omega)
        rw [← hk] at hh
        omega
    have hc : (4*d)/f = k :=
      Int.ediv_eq_of_eq_mul_left (by omega) (hk.trans (Int.mul_comm f k))
    exact ⟨k,hklo,hkhi,hk,by simp [code,hc]⟩
  have hnd' : (steps.map code).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (l := steps) ?_ hnd
    intro a b ha hb hab hsame
    obtain ⟨ka,ka1,_,haeq,hca⟩ := hk ha
    obtain ⟨kb,kb1,_,hbeq,hcb⟩ := hk hb
    have hka := Int.toNat_of_nonneg (show 0 ≤ ka by omega)
    have hkb := Int.toNat_of_nonneg (show 0 ≤ kb by omega)
    have he : ka = kb := by omega
    apply hab
    rw [he] at haeq
    omega
  have hr : steps.map code ⊆ List.range 13 := by
    intro z hz
    obtain ⟨d,hd,hz⟩ := List.mem_map.mp hz
    obtain ⟨k,kl,ku,_,hc⟩ := hk hd
    have hnat := Int.toNat_of_nonneg (show 0 ≤ k by omega)
    apply List.mem_range.mpr
    omega
  simpa using hnd'.length_le_of_subset hr

/-- Window-facing endpoint: E contains at most six exterior marks; every
anchor mark is divisible by f. Every selected step supplies a consecutive
pair in the union. If both six-hit blocks exist, the full packet has at
most thirteen labels, ruling out coexistence in a sixteen-label packet. -/
theorem quarter_grid_two_long_cap {E steps : List Int} {f N t a g b : Int}
    (hf : 0 < f) (hwidth : 3*N ≤ 10*f) (hE : E.length ≤ 6)
    (hnd : steps.Nodup)
    (hrange : ∀ d ∈ steps, 0 < d ∧ d ≤ N)
    (hpairs : ∀ d ∈ steps, ∃ z, (f ∣ z ∨ z ∈ E) ∧ (f ∣ z+d ∨ z+d ∈ E))
    (ht : 2*t = 3*f) (ha : t ∣ a)
    (hfirst : ∀ i : Fin 6, f ∣ a+(i.val : Int)*t ∨ a+(i.val : Int)*t ∈ E)
    (hg : 0 < g) (hng : ¬ f ∣ 2*g) (hb : g ∣ b)
    (hsecond : ∀ i : Fin 6, f ∣ b+(i.val : Int)*g ∨ b+(i.val : Int)*g ∈ E) :
    steps.length ≤ 13 := by
  obtain ⟨u,v,w,hu,hv,hw,huv,hvw,hu2,hv2,hw2⟩ := three_half_grid_marks hf ht ha hfirst
  have hrow (i : Fin 6) (hh : ¬ f ∣ 2*(b+(i.val : Int)*g)) :
      b+(i.val : Int)*g ∈ E := by
    rcases hsecond i with hd | hd
    · exfalso
      exact hh (Int.dvd_trans hd (Int.dvd_mul_left _ _))
    · exact hd
  have hsat := (quarter_grid_saturation hE hg hng hb hu hv hw huv hvw hu2 hv2 hw2 hrow).2
  have hex {z : Int} (hz : f ∣ z ∨ z ∈ E) : f ∣ 4*z := by
    rcases hz with hz | hz
    · exact Int.dvd_trans hz (Int.dvd_mul_left _ _)
    · exact hsat z hz
  apply quarter_grid_step_cap hf hwidth hnd
  intro d hd
  obtain ⟨hp,hN⟩ := hrange d hd
  obtain ⟨z,hz,hzd⟩ := hpairs d hd
  have hdiff := Int.dvd_sub (hex hzd) (hex hz)
  exact ⟨hp,hN,by simpa only [show 4*(z+d)-4*z=4*d by omega] using hdiff⟩

/-- The count to use once the row classifier supplies both independent
caps. The final term is the possible aligned two-hit row. -/
theorem five_four_or_five_rows {pure medium long aligned : Nat}
    (hsize : 16 ≤ pure+medium+long+aligned) (hpure : pure ≤ 8)
    (hlong : long ≤ 2) (ha : aligned ≤ 1) :
    5 ≤ medium ∧ (aligned = 0 → 6 ≤ medium) := by
  omega

-- Exact coexistence control in the strict open window (20, 59).
-- The theorem excludes a sixteen-label packet, not this three-label packet.
example :
    (List.range 60 |>.filter (fun x => decide (20 < x ∧ x < 59 ∧ 4 ∣ x))).length = 9 ∧
    (List.range 60 |>.filter (fun x => decide (20 < x ∧ x < 59 ∧ 6 ∣ x))).length = 6 ∧
    (List.range 60 |>.filter (fun x => decide (20 < x ∧ x < 59 ∧ 7 ∣ x))).length = 6 ∧
    (List.range 60 |>.filter (fun x => decide (20 < x ∧ x < 59 ∧
      (4 ∣ x ∨ 6 ∣ x ∨ 7 ∣ x)))).length = 15 := by decide +kernel

-- The quotient bound 13 cannot be improved using the step interval alone.
example :
    let steps := (List.range 13).map (fun i : Nat => (i : Int)+1)
    steps.Nodup ∧ steps.length = 13 ∧
      ∀ d ∈ steps, 0 < d ∧ d ≤ 13 ∧ (4 : Int) ∣ 4*d := by decide +kernel

#print axioms quarter_off_three
#print axioms quarter_grid_saturation
#print axioms three_half_grid_marks
#print axioms quarter_grid_step_cap
#print axioms quarter_grid_two_long_cap
#print axioms five_four_or_five_rows

end Erdos650NineHit
