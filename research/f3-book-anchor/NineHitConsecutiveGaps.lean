import NineHitRealWindow

set_option autoImplicit false

namespace Erdos650NineHit

/-- Each consecutive anchor gap contains a different smaller-row mark. -/
private theorem gap_data {X U d f k : Nat} {labels : List Nat}
    (hf : f ∈ labels) (hfpos : 0 < f) (hlt : f < d)
    (hk : k ≤ (hitRow (windowUnion X U labels) d).length) :
    k + (k - 1) ≤ (windowUnion X U labels).length ∧
    ∃ t, X < d*t ∧ (∀ i, i < k → d*(t+i) < U) ∧
      ∀ L : List Nat, L.Nodup →
        (∀ z ∈ L, z ∈ windowUnion X U labels ∧ ¬ d ∣ z ∧ (¬ f ∣ z ∨ ∃ u, d ∣ u ∧ u+f < z ∧ z < u+d)) →
        k + (k-1) + L.length ≤ (windowUnion X U labels).length := by
  let marks := windowUnion X U labels
  change k ≤ (hitRow marks d).length at hk
  let start := X / d + 1
  let a (i : Nat) := d * (start + i)
  have hdpos : 0 < d := by omega
  have hleft (i : Nat) : X < a i := by
    have hdiv := Nat.div_add_mod X d
    have hmod := Nat.mod_lt X hdpos
    have hmul := Nat.mul_le_mul_left d (show X / d + 1 ≤ start + i by
      dsimp [start]
      omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    dsimp [a]
    omega
  have hanchor (i : Nat) (hi : i < k) : a i < U := by
    by_contra hn
    have hsubset : hitRow marks d ⊆ (List.range i).map a := by
      intro z hz
      obtain ⟨hm, hzdiv⟩ := List.mem_filter.mp hz
      obtain ⟨hzx, hzu, _⟩ := mem_windowUnion.mp hm
      obtain ⟨q, hq⟩ := divisibleBy_eq_true.mp hzdiv
      have hqstart : start ≤ q := by
        by_contra h
        have hle := Nat.mul_le_mul_left d (show q ≤ X / d by
          dsimp [start] at h
          omega)
        have hdiv := Nat.div_add_mod X d
        omega
      have hqi : q - start < i := by
        by_contra h
        have hle := Nat.mul_le_mul_left d (show start + i ≤ q by omega)
        dsimp [a] at hn
        omega
      exact List.mem_map.mpr ⟨q - start, List.mem_range.mpr hqi,
        by have he : start + (q - start) = q := by omega
           simp only [a, he, hq]⟩
    have hnod : (hitRow marks d).Nodup :=
      List.Sublist.nodup List.filter_sublist
        (List.Sublist.nodup List.filter_sublist List.nodup_range)
    have hlen := hnod.length_le_of_subset hsubset
    simp only [List.length_map, List.length_range] at hlen
    omega
  let b (i : Nat) := f * (a i / f + 1)
  have hgap (i : Nat) : a i < b i ∧ b i < a (i+1) := by
    have hdiv := Nat.div_add_mod (a i) f
    have hmod := Nat.mod_lt (a i) hfpos
    have hb : b i = f * (a i / f) + f := by simp [b, Nat.mul_add]
    have ha : a (i+1) = a i + d := by simp [a, ← Nat.add_assoc, Nat.mul_add]
    omega
  have hmono (i j : Nat) (h : i < j) : b i < b j := by
    have hle : a (i+1) ≤ a j := by
      exact Nat.mul_le_mul_left d (by omega)
    exact lt_trans (lt_of_lt_of_le (hgap i).2 hle) (hgap j).1
  have hnot (i : Nat) : ¬ d ∣ b i := by
    rintro ⟨q, hq⟩
    have hlt' : start + i < q := by
      by_contra hn
      have hle := Nat.mul_le_mul_left d (show q ≤ start + i by omega)
      have hh := (hgap i).1
      dsimp [a] at hh
      omega
    have hle := Nat.mul_le_mul_left d (show start + (i+1) ≤ q by omega)
    have hh := (hgap i).2
    dsimp [a] at hh
    omega
  have hbNodup : ((List.range (k-1)).map b).Nodup :=
    List.nodup_range.map b (fun i j h he =>
      (Nat.lt_or_gt_of_ne h).elim
        (fun hij => (ne_of_lt (hmono i j hij)) he)
        (fun hji => (ne_of_lt (hmono j i hji)) he.symm))
  have hbsubset : (List.range (k-1)).map b ⊆
      marks.filter (fun v => !divisibleBy d v) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have hi' := List.mem_range.mp hi
    have hbX := lt_trans (hleft i) (hgap i).1
    have hbU := lt_trans (hgap i).2 (hanchor (i+1) (by omega))
    have hbf : f ∣ b i := ⟨a i / f + 1, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨mem_windowUnion.mpr ⟨hbX, hbU, f, hf, hbf⟩, ?_⟩
    simp [divisibleBy, hnot i]
  have hbcount := hbNodup.length_le_of_subset hbsubset
  simp only [List.length_map, List.length_range] at hbcount
  have partition (xs : List Nat) : (hitRow xs d).length +
      (xs.filter (fun v => !divisibleBy d v)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      change ((xs.filter (divisibleBy d)).length +
        (xs.filter (fun v => !divisibleBy d v)).length = xs.length) at ih
      cases hv : divisibleBy d v <;> simp [hitRow, hv] <;> omega
  have hp := partition marks
  constructor
  · change k + (k - 1) ≤ marks.length
    omega
  refine ⟨start, by simpa [a] using hleft 0, hanchor, ?_⟩
  intro L nod good
  have dis : List.Disjoint L ((List.range (k-1)).map b) := by
    intro z hz he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    rcases (good _ hz).2.2 with no | ⟨u,du,ul,ur⟩
    · exact no ⟨a i / f + 1, rfl⟩
    have ai : d ∣ a i := ⟨_,rfl⟩
    have bound : b i ≤ a i + f := by
      have := Nat.div_add_mod (a i) f
      unfold b
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have sep := Nat.le_of_dvd (show 0 < a i-u by omega) (Nat.dvd_sub ai du)
    have := (hgap i).1
    omega
  have allnod := List.nodup_append.mpr ⟨nod,hbNodup,
    fun _ hx _ hy eq => dis hx (eq.symm ▸ hy)⟩
  have sub : L ++ (List.range (k-1)).map b ⊆ marks.filter (fun v => !divisibleBy d v) := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_filter.mpr ⟨(good v h).1, by simp [divisibleBy, (good v h).2.1]⟩
    · exact hbsubset h
  have count := allnod.length_le_of_subset sub
  simp only [List.length_append, List.length_map, List.length_range] at count
  change k + (k-1) + L.length ≤ marks.length
  omega

/-- Each consecutive anchor gap contains a different smaller-row mark. -/
theorem gap_packing {X U d f k : Nat} {labels : List Nat}
    (hf : f ∈ labels) (hfpos : 0 < f) (hlt : f < d)
    (hk : k ≤ (hitRow (windowUnion X U labels) d).length) :
    k + (k - 1) ≤ (windowUnion X U labels).length := by
  exact (gap_data hf hfpos hlt hk).1

/-- Two successive gaps contain a mark missed by both the anchor and g. -/
private theorem extra {d f g t : Nat} (hfpos : 0 < f) (hfg : f < g) (hgd : g < d) :
    ∃ z, d*t < z ∧ z < d*t + 2*d ∧ f ∣ z ∧ ¬ d ∣ z ∧ ¬ g ∣ z := by
  apply Classical.byContradiction
  intro bad
  let b := f * (d*t / f + 1)
  have base : f ∣ b := ⟨_, rfl⟩
  have bounds : d*t < b ∧ b ≤ d*t + f := by
    have hd := Nat.div_add_mod (d*t) f
    have hm := Nat.mod_lt (d*t) hfpos
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have off {u v : Nat} (hu : d ∣ u) (hl : u < v) (hr : v < u+d) : ¬ d ∣ v := by
    intro hv
    have hle := Nat.le_of_dvd (show 0 < v-u by omega) (Nat.dvd_sub hv hu)
    omega
  have force (z : Nat) (hz : f ∣ z) (l : d*t < z) (r : z < d*t+2*d) (no : ¬ d ∣ z) :
      g ∣ z := Classical.byContradiction fun hn => bad ⟨z,l,r,hz,no,hn⟩
  have gb := force b base (by omega) (by omega)
    (off (Nat.dvd_mul_right d t) bounds.1 (by omega))
  have mid : d ∣ b+f := by
    by_contra hn
    have gm := force (b+f) (Nat.dvd_add base (Nat.dvd_refl f)) (by omega) (by omega) hn
    have gf : g ∣ f := by simpa using Nat.dvd_sub gm gb
    exact (Nat.not_le_of_lt hfg) (Nat.le_of_dvd hfpos gf)
  have le := Nat.le_of_dvd (show 0 < b+f-d*t by omega)
    (Nat.dvd_sub mid (Nat.dvd_mul_right d t))
  have eq : b+f = d*t+d := by
    by_contra hn
    exact off (Nat.dvd_add (Nat.dvd_mul_right d t) (Nat.dvd_refl d))
      (by omega) (by omega) mid
  have gl := force (b+f+f) (Nat.dvd_add (Nat.dvd_add base (Nat.dvd_refl f)) (Nat.dvd_refl f))
    (by omega) (by omega) (off mid (by omega) (by omega))
  have gg := Nat.dvd_sub gl gb
  obtain ⟨q,hq⟩ := gg
  have q2 : 2 ≤ q := by
    by_contra hn
    have hle := Nat.mul_le_mul_left g (show q ≤ 1 by omega)
    rw [Nat.mul_one] at hle
    omega
  have hle := Nat.mul_le_mul_left g q2
  omega

/-- Pack one g mark per gap and one additional f mark per disjoint gap pair. -/
theorem two_smaller_force_extra {X U d f g k : Nat} {labels : List Nat}
    (hf : f ∈ labels) (hg : g ∈ labels) (hfpos : 0 < f)
    (hfg : f < g) (hgd : g < d)
    (hk : k ≤ (hitRow (windowUnion X U labels) d).length) :
    k + (k-1) + (k-1)/2 ≤ (windowUnion X U labels).length := by
  obtain ⟨t,lo,hi,pack⟩ := (gap_data hg (by omega) hgd hk).2
  let z (i : Nat) := Classical.choose (extra (t := t+2*i) hfpos hfg hgd)
  have spec (i : Nat) : d*(t+2*i) < z i ∧ z i < d*(t+2*i)+2*d ∧
      f ∣ z i ∧ ¬ d ∣ z i ∧ ¬ g ∣ z i :=
    Classical.choose_spec (extra (t := t+2*i) hfpos hfg hgd)
  have sep (i j : Nat) (h : i < j) : z i < d*(t+2*j) := by
    have hm := Nat.mul_le_mul_left d (show t+2*i+2 ≤ t+2*j by omega)
    rw [Nat.mul_add d (t+2*i) 2, Nat.mul_comm d 2] at hm
    exact Nat.lt_of_lt_of_le (spec i).2.1 hm
  have mono (i j : Nat) (h : i < j) : z i < z j :=
    Nat.lt_trans (sep i j h) (spec j).1
  let L := (List.range ((k-1)/2)).map z
  have nod : L.Nodup :=
    List.nodup_range.map z (fun i j h he =>
      (Nat.lt_or_gt_of_ne h).elim
        (fun hij => (ne_of_lt (mono i j hij)) he)
        (fun hji => (ne_of_lt (mono j i hji)) he.symm))
  have good (v : Nat) (hv : v ∈ L) :
      v ∈ windowUnion X U labels ∧ ¬ d ∣ v ∧ (¬ g ∣ v ∨ ∃ u, d ∣ u ∧ u+g < v ∧ v < u+d) := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hv
    have bound := List.mem_range.mp hi'
    have low := Nat.mul_le_mul_left d (show t ≤ t+2*i by omega)
    have top := Nat.lt_trans (sep i (i+1) (by omega)) (hi (2*(i+1)) (by omega))
    obtain ⟨hl,_,hdvd,hn,hg'⟩ := spec i
    exact ⟨mem_windowUnion.mpr ⟨by omega,top,f,hf,hdvd⟩,hn,Or.inl hg'⟩
  simpa only [L, List.length_map, List.length_range] using pack L nod good

-- A later g-multiple in the same gap is also available for packing.
private def Bonus (d f g z : Nat) : Prop :=
  ¬ d ∣ z ∧ ((f ∣ z ∧ ¬ g ∣ z) ∨
    (g ∣ z ∧ ∃ u, d ∣ u ∧ u+g < z ∧ z < u+d))

private theorem between_marks {d u z : Nat} (hu : d ∣ u)
    (l : u < z) (r : z < u+d) : ¬ d ∣ z := by
  intro h
  have := Nat.le_of_dvd (show 0 < z-u by omega) (Nat.dvd_sub h hu)
  omega

private theorem one_bonus {d f g t : Nat} (p : 0 < f) (h : f < g) (j : g < d) :
    ∃ z, d*t < z ∧ z < d*t+2*d ∧ Bonus d f g z := by
  obtain ⟨z,l,r,a,b,c⟩ := extra (t := t) p h j
  exact ⟨z,l,r,b,Or.inl ⟨a,c⟩⟩

set_option maxHeartbeats 1500000 in
private theorem three_gaps {d f g t : Nat} (p : 0 < f) (h : f < g) (j : g < d) :
    ∃ x y, d*t < x ∧ x < y ∧ y < d*t+3*d ∧ Bonus d f g x ∧ Bonus d f g y := by
  by_contra bad
  let a := d*t
  have da : d ∣ a := Nat.dvd_mul_right d t
  have dm := Nat.dvd_add da (Nat.dvd_refl d)
  have dr : d ∣ a+2*d := Nat.dvd_add da (Nat.dvd_mul_left d 2)
  have left (z : Nat) (l : a < z) (r : z < a+d) (u : f ∣ z) : g ∣ z := by
    by_contra v
    obtain ⟨y,yl,yr,yb⟩ := one_bonus (t := t+1) p h j
    rw [Nat.mul_add,Nat.mul_one] at yl yr
    exact bad ⟨z,y,l,by change z < d*t+d at r; omega,by omega,
      ⟨between_marks da l r,Or.inl ⟨u,v⟩⟩,yb⟩
  have right (z : Nat) (l : a+2*d < z) (r : z < a+3*d) (u : f ∣ z) : g ∣ z := by
    by_contra v
    obtain ⟨x,xl,xr,xb⟩ := one_bonus (t := t) p h j
    exact bad ⟨x,z,xl,lt_trans xr l,r,xb,
      between_marks dr l (by omega),Or.inl ⟨u,v⟩⟩
  let b := f*(a/f+1)
  let c := f*((a+3*d-1)/f)
  have fb : f ∣ b := ⟨_,rfl⟩
  have fc : f ∣ c := ⟨_,rfl⟩
  have bl : a < b ∧ b ≤ a+f := by
    have := Nat.div_add_mod a f
    have := Nat.mod_lt a p
    unfold b
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have cr : c < a+3*d ∧ a+3*d ≤ c+f := by
    have := Nat.div_add_mod (a+3*d-1) f
    have := Nat.mod_lt (a+3*d-1) p
    unfold c
    omega
  have gb := left b bl.1 (by omega) fb
  have gc := right c (by omega) cr.1 fc
  have bf := Nat.dvd_add fb (Nat.dvd_refl f)
  have cf := Nat.dvd_sub fc (Nat.dvd_refl f)
  have nb : ¬ g ∣ b+f := between_marks gb (by omega) (by omega)
  have nc : ¬ g ∣ c-f := by
    intro u
    exact between_marks u (show c-f < c by omega) (by omega) gc
  have l : a+d ≤ b+f := by
    by_contra e
    exact nb (left _ (by omega) (by omega) bf)
  have r : c-f ≤ a+2*d := by
    by_contra e
    exact nc (right _ (by omega) (by omega) cf)
  have bg := Nat.dvd_add gb (Nat.dvd_refl g)
  have cg := Nat.dvd_sub gc (Nat.dvd_refl g)
  have eq : b+g = c-g := by
    by_contra ne
    have sep := Nat.le_of_dvd (show 0 < c-g-b by omega) (Nat.dvd_sub cg gb)
    have sep' := Nat.le_of_dvd (show 0 < c-g-(b+g) by omega) (Nat.dvd_sub cg bg)
    have bonus : Bonus d f g (c-g) :=
      ⟨between_marks dm (by omega) (by omega),Or.inr ⟨cg,a+d,dm,by omega,by omega⟩⟩
    obtain ⟨z,zl,zr,zf,zd,zg⟩ := extra (t := t) p h j
    have bz : Bonus d f g z := ⟨zd,Or.inl ⟨zf,zg⟩⟩
    have neq : z ≠ c-g := fun e => zg (e.symm ▸ cg)
    change a < z at zl
    change z < a+2*d at zr
    rcases Nat.lt_or_gt_of_ne neq with e | e
    · exact bad ⟨z,c-g,zl,e,by change c-g < a+3*d; omega,bz,bonus⟩
    · exact bad ⟨c-g,z,by change a < c-g; omega,e,by change z < a+3*d; omega,bonus,bz⟩
  have mid := Nat.le_of_dvd (show 0 < c-f-(b+f) by omega) (Nat.dvd_sub cf bf)
  exact bad ⟨b+f,c-f,by change a < b+f; omega,by omega,
    by change c-f < a+3*d; omega,
    ⟨between_marks dm (by omega) (by omega),Or.inl ⟨bf,nb⟩⟩,
    ⟨between_marks dm (by omega) (by omega),Or.inl ⟨cf,nc⟩⟩⟩

private theorem pack_blocks {d f g : Nat} (p : 0 < f) (h : f < g) (j : g < d)
    (n t : Nat) : ∃ L : List Nat, L.Nodup ∧ L.length = (2*n)/3 ∧
      ∀ z ∈ L, d*t < z ∧ z < d*(t+n) ∧ Bonus d f g z := by
  match n with
  | 0 => exact ⟨[],by simp⟩
  | 1 => exact ⟨[],by simp⟩
  | 2 =>
    obtain ⟨z,l,r,b⟩ := one_bonus (t := t) p h j
    refine ⟨[z],by simp,rfl,?_⟩
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨l,by rw [Nat.mul_add,Nat.mul_comm d 2]; exact r,b⟩
  | m+3 =>
    obtain ⟨x,y,l,e,r,bx,by'⟩ := three_gaps (t := t) p h j
    obtain ⟨L,nod,len,good⟩ := pack_blocks p h j m (t+3)
    have cut : d*(t+3) = d*t+3*d := by rw [Nat.mul_add,Nat.mul_comm d 3]
    have top : d*(t+3+m) = d*(t+(m+3)) := by congr 1; omega
    have bound (z : Nat) (hz : z ∈ L) : y < z := by
      have := (good z hz).1
      omega
    have nx : x ∉ L := fun u => Nat.lt_asymm e (bound x u)
    have ny : y ∉ L := fun u => Nat.lt_irrefl y (bound y u)
    have le := Nat.mul_le_mul_left d (show t+3 ≤ t+(m+3) by omega)
    refine ⟨x::y::L,by simp [ne_of_lt e,nx,ny,nod],by simp only [List.length_cons]; omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨l,by omega,bx⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by omega,by omega,by'⟩
    obtain ⟨a,b,c⟩ := good z hz
    exact ⟨by omega,by omega,c⟩

/-- Sharp at every k ≥ 1. Steps 2,3,4 from 4 through 4k have
    2k-1 even marks and floor(2(k-1)/3) odd multiples of three. -/
theorem sharp_three_row_packing {X U d f g k : Nat} {labels : List Nat}
    (hf : f ∈ labels) (hg : g ∈ labels) (hp : 0 < f)
    (hfg : f < g) (hgd : g < d)
    (hk : k ≤ (hitRow (windowUnion X U labels) d).length) :
    k + (k-1) + (2*(k-1))/3 ≤ (windowUnion X U labels).length := by
  by_cases zero : k = 0
  · simp [zero]
  obtain ⟨t,lo,hi,pack⟩ := (gap_data hg (by omega) hgd hk).2
  obtain ⟨L,nod,len,good⟩ := pack_blocks hp hfg hgd (k-1) t
  rw [← len]
  apply pack L nod
  intro z hz
  obtain ⟨l,r,nd,b⟩ := good z hz
  have left := lt_trans lo l
  have right := lt_trans r (hi (k-1) (by omega))
  rcases b with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨mem_windowUnion.mpr ⟨left,right,f,hf,u⟩,nd,Or.inl v⟩
  · exact ⟨mem_windowUnion.mpr ⟨left,right,g,hg,u⟩,nd,Or.inr v⟩

example : (windowUnion 3 29 [2,3,4]).length = 17 ∧
    (hitRow (windowUnion 3 29 [2,3,4]) 4).length = 7 := by decide

/-- Equality for every positive number n+1 of anchor hits. -/
theorem three_row_attainment (n : Nat) :
    let M := windowUnion 3 (4*n+5) [2,3,4]
    (hitRow M 4).length = n+1 ∧ M.length = 2*n+1+(2*n)/3 := by
  let M := windowUnion 3 (4*n+5) [2,3,4]
  let A := (List.range (n+1)).map (fun i => 4*(i+1))
  have nod : A.Nodup := List.nodup_range.map (fun i => 4*(i+1)) (by
    intro i j h e
    change 4*(i+1) = 4*(j+1) at e
    omega)
  have sub : A ⊆ hitRow M 4 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have := List.mem_range.mp hi
    have d : 4 ∣ 4*(i+1) := Nat.dvd_mul_right _ _
    exact List.mem_filter.mpr ⟨mem_windowUnion.mpr ⟨by omega,by omega,4,by decide,d⟩,
      divisibleBy_eq_true.mpr d⟩
  have low := nod.length_le_of_subset sub
  simp only [A,List.length_map,List.length_range] at low
  let E := (List.range (2*n+1)).map (fun i => 2*i+4)
  let O := (List.range ((2*n)/3)).map (fun i => 6*i+9)
  have cover : M ⊆ E ++ O := by
    intro z hz
    obtain ⟨l,r,f,hf,hz'⟩ := mem_windowUnion.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    apply List.mem_append.mpr
    by_cases ev : 2 ∣ z
    · exact Or.inl (List.mem_map.mpr ⟨z/2-2,List.mem_range.mpr (by omega),by omega⟩)
    have three : 3 ∣ z := by
      rcases hf with rfl | rfl | rfl
      · contradiction
      · exact hz'
      · exact False.elim (ev (Nat.dvd_trans (by decide : 2 ∣ 4) hz'))
    obtain ⟨q,hq⟩ := three
    have odd : ¬ 2 ∣ q := by
      intro u
      apply ev
      rw [hq]
      exact Nat.dvd_trans u (Nat.dvd_mul_left q 3)
    have form : z = 6*(q/2)+3 := by omega
    exact Or.inr (List.mem_map.mpr ⟨q/2-1,List.mem_range.mpr (by omega),by omega⟩)
  have mn : M.Nodup := List.Sublist.nodup List.filter_sublist List.nodup_range
  have up := mn.length_le_of_subset cover
  simp only [E,O,List.length_append,List.length_map,List.length_range] at up
  have bound := sharp_three_row_packing (labels := [2,3,4]) (f := 2) (g := 3)
    (X := 3) (U := 4*n+5) (d := 4) (k := (hitRow M 4).length)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Nat.le_refl _)
  change _ ≤ M.length at bound
  change (hitRow M 4).length = n+1 ∧ M.length = _
  omega

#print axioms three_row_attainment

#print axioms sharp_three_row_packing

/-- Cap-free minimum-step conclusion for the actual strict real window. -/
theorem real_nine_hit_le_every_positive_step {x : ℝ} {N d : Nat}
    {labels : List Nat}
    (hcard : (realWindowUnion x N labels).length ≤ 15)
    (h9 : 9 ≤ (hitRow (realWindowUnion x N labels) d).length) :
    ∀ f ∈ labels, 0 < f → d ≤ f := by
  intro f hf hfpos
  by_contra h
  have hgap := gap_packing (X := Nat.floor x) (U := Nat.ceil (x+3*(N : ℝ))) hf hfpos (show f < d by omega) h9
  change 17 ≤ (realWindowUnion x N labels).length at hgap
  omega

example : (windowUnion 6 64 [7, 6]).length = 17 := by decide
example : (windowUnion 10 100 [11, 10]).length = 17 := by decide
example : (windowUnion 1 19 [2, 1]).length = 17 := by decide

/-- Two distinct selected positive steps cannot both hit nine marks in a
packet of at most fifteen marks. Apply the minimum-step conclusion in both
directions; no maximal-row or width hypothesis is required. -/
theorem real_nine_hit_anchor_unique {x : ℝ} {N d f : Nat} {labels : List Nat}
    (hcard : (realWindowUnion x N labels).length ≤ 15)
    (hd : d ∈ labels) (hf : f ∈ labels) (hdpos : 0 < d) (hfpos : 0 < f)
    (hd9 : 9 ≤ (hitRow (realWindowUnion x N labels) d).length)
    (hf9 : 9 ≤ (hitRow (realWindowUnion x N labels) f).length) :
    d = f := by
  exact Nat.le_antisymm
    (real_nine_hit_le_every_positive_step hcard hd9 f hf hfpos)
    (real_nine_hit_le_every_positive_step hcard hf9 d hd hdpos)

-- Nine cannot be weakened to eight: both selected rows reach eight at 15 marks.
example : (windowUnion 1 17 [1, 2]).length = 15 ∧
    8 ≤ (hitRow (windowUnion 1 17 [1, 2]) 1).length ∧
    8 ≤ (hitRow (windowUnion 1 17 [1, 2]) 2).length := by decide

/-- Among three distinct positive selected steps, the largest cannot
hit seven marks in a strict real window with at most fifteen marks. -/
theorem real_seven_hit_exclusion {x : ℝ} {N d f g : Nat} {labels : List Nat}
    (cap : (realWindowUnion x N labels).length ≤ 15)
    (hf : f ∈ labels) (hg : g ∈ labels) (hp : 0 < f)
    (hfg : f < g) (hgd : g < d) :
    (hitRow (realWindowUnion x N labels) d).length ≤ 6 := by
  by_contra hn
  have hk : 7 ≤ (hitRow (realWindowUnion x N labels) d).length := by omega
  have h := two_smaller_force_extra (X := Nat.floor x)
    (U := Nat.ceil (x+3*(N : ℝ))) (k := 7) hf hg hp hfg hgd hk
  change 16 ≤ (realWindowUnion x N labels).length at h
  omega

-- The open interval (3.5,24.5) has length 3*7. Six hits are possible.
example : (windowUnion 3 25 [2,3,4]).length = 14 ∧
    (hitRow (windowUnion 3 25 [2,3,4]) 4).length = 6 := by decide

#print axioms two_smaller_force_extra
#print axioms real_seven_hit_exclusion
#print axioms gap_packing
#print axioms real_nine_hit_le_every_positive_step
#print axioms real_nine_hit_anchor_unique


/-- Exact feasibility in a genuine open 3N window. For n+1 ≥ 4 hits,
    the minimum budget is attained with legal steps 6, 9, 12. -/
theorem real_three_row_threshold (n m : Nat) (hn : 3 ≤ n) :
    (∃ (x : ℝ) (N f g d : Nat), 1 ≤ x ∧ 0 < f ∧ f < g ∧ g < d ∧ d ≤ N ∧
      n+1 ≤ (hitRow (realWindowUnion x N [f,g,d]) d).length ∧
      (realWindowUnion x N [f,g,d]).length ≤ m) ↔ 8*n < 3*m := by
  constructor
  · rintro ⟨x,N,f,g,d,_,p,h,j,_,hits,cap⟩
    unfold realWindowUnion at hits cap
    have b := sharp_three_row_packing (f := f) (g := g) (by simp) (by simp) p h j hits
    omega
  intro budget
  let N := 4*n+2
  let W := windowUnion 9 (12*n+15) [6,9,12]
  have phase : realWindowUnion ((9 : Nat) : ℝ) N [6,9,12] = W := by
    unfold realWindowUnion
    rw [realWindow_phase _ _ (Nat.cast_nonneg _), Nat.floor_natCast, if_pos rfl]
    rw [show 9+3*N+0 = 12*n+15 by unfold N; omega]
  refine ⟨((9 : Nat) : ℝ),N,6,9,12,?_,by decide,by decide,by decide,
    by unfold N; omega,?_⟩
  · exact_mod_cast (by decide : (1 : Nat) ≤ 9)
  rw [phase]
  constructor
  · let A := (List.range (n+1)).map (fun i => 12*(i+1))
    have nod : A.Nodup := List.nodup_range.map (fun i => 12*(i+1)) (by
      intro i j h e
      change 12*(i+1) = 12*(j+1) at e
      omega)
    have sub : A ⊆ hitRow W 12 := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have := List.mem_range.mp hi
      have d : 12 ∣ 12*(i+1) := Nat.dvd_mul_right _ _
      exact List.mem_filter.mpr ⟨mem_windowUnion.mpr ⟨by omega,by omega,12,by decide,d⟩,
        divisibleBy_eq_true.mpr d⟩
    simpa only [A,List.length_map,List.length_range] using nod.length_le_of_subset sub
  · let M := windowUnion 3 (4*n+5) [2,3,4]
    have cover : W ⊆ M.map (fun i => 3*i) := by
      intro z hz
      obtain ⟨l,r,f,hf,hz'⟩ := mem_windowUnion.mp hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      obtain ⟨q,rfl⟩ := hz'
      rcases hf with rfl | rfl | rfl
      · exact List.mem_map.mpr ⟨2*q,mem_windowUnion.mpr
          ⟨by omega,by omega,2,by decide,Nat.dvd_mul_right _ _⟩,by omega⟩
      · exact List.mem_map.mpr ⟨3*q,mem_windowUnion.mpr
          ⟨by omega,by omega,3,by decide,Nat.dvd_mul_right _ _⟩,by omega⟩
      · exact List.mem_map.mpr ⟨4*q,mem_windowUnion.mpr
          ⟨by omega,by omega,4,by decide,Nat.dvd_mul_right _ _⟩,by omega⟩
    have nod : W.Nodup := List.Sublist.nodup List.filter_sublist List.nodup_range
    have up := nod.length_le_of_subset cover
    rw [List.length_map] at up
    have count : M.length = 2*n+1+(2*n)/3 := (three_row_attainment n).2
    omega

#print axioms real_three_row_threshold


private theorem anchors_from {X U f g d a k : Nat}
    (p : 0 < f) (h : f < g) (j : g < d) (da : d ∣ a)
    (l : X < a) (r : a + (k-1)*d < U) :
    k+(k-1)+2*(k-1)/3 ≤ (windowUnion X U [f,g,d]).length := by
  apply sharp_three_row_packing (f := f) (g := g) (d := d)
    (by simp) (by simp) p h j
  let A := (List.range k).map (fun i => a+i*d)
  have nod : A.Nodup := List.nodup_range.map (fun i => a+i*d) (by
    intro i t ne e
    change a+i*d = a+t*d at e
    have hd : 0 < d := by omega
    rcases Nat.lt_or_gt_of_ne ne with u | u
    · have := Nat.mul_lt_mul_of_pos_right u hd
      omega
    · have := Nat.mul_lt_mul_of_pos_right u hd
      omega)
  have sub : A ⊆ hitRow (windowUnion X U [f,g,d]) d := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have := List.mem_range.mp hi
    have le := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    have dv := Nat.dvd_add da (Nat.dvd_mul_left d i)
    exact List.mem_filter.mpr ⟨mem_windowUnion.mpr ⟨by omega,by omega,d,by simp,dv⟩,
      divisibleBy_eq_true.mpr dv⟩
  simpa only [A,List.length_map,List.length_range] using nod.length_le_of_subset sub

-- The aligned case can lose both boundary hits. Restore the two endpoints
-- temporarily and charge them against the four-hit lower bound.
private theorem six_floor {X U f g d : Nat} (pos : 1 ≤ X) (width : X+3*d ≤ U)
    (p : 0 < f) (h : f < g) (j : g < d) :
    6 ≤ (windowUnion X U [f,g,d]).length := by
  by_cases eq : d ∣ X
  · have b := anchors_from (X := X-1) (U := U+1) (k := 4) p h j eq
      (by omega) (by omega)
    have nod : (windowUnion (X-1) (U+1) [f,g,d]).Nodup :=
      List.Sublist.nodup List.filter_sublist List.nodup_range
    have sub : windowUnion (X-1) (U+1) [f,g,d] ⊆ X :: U :: windowUnion X U [f,g,d] := by
      intro z hz
      obtain ⟨l,r,w⟩ := mem_windowUnion.mp hz
      by_cases a : z = X
      · exact List.mem_cons.mpr (Or.inl a)
      by_cases c : z = U
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl c)))
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
        (Or.inr (mem_windowUnion.mpr ⟨by omega,by omega,w⟩))))
    have up := nod.length_le_of_subset sub
    simp only [List.length_cons] at up
    omega
  have mod := Nat.mod_lt X (show 0 < d by omega)
  have nz : X % d ≠ 0 := fun e => eq (Nat.dvd_of_mod_eq_zero e)
  have div := Nat.div_add_mod X d
  have a := Nat.dvd_add (Nat.dvd_mul_right d (X/d)) (Nat.dvd_refl d)
  exact anchors_from (k := 3) p h j a (by omega) (by omega)

/-- All positive hit targets, including the small-window boundary cases. -/
theorem real_three_row_exact (n m : Nat) :
    (∃ (x : ℝ) (N f g d : Nat), 1 ≤ x ∧ 0 < f ∧ f < g ∧ g < d ∧ d ≤ N ∧
      n+1 ≤ (hitRow (realWindowUnion x N [f,g,d]) d).length ∧
      (realWindowUnion x N [f,g,d]).length ≤ m) ↔ 6 ≤ m ∧ 8*n < 3*m := by
  by_cases hn : 3 ≤ n
  · rw [real_three_row_threshold n m hn]
    omega
  constructor
  · rintro ⟨x,N,f,g,d,hx,p,h,j,hd,_,cap⟩
    have pos : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
    have width := (realWindow_phase_bounds x N (by linarith)).1
    unfold realWindowUnion at cap
    have b := six_floor (X := Nat.floor x) (U := Nat.ceil (x+3*(N : ℝ)))
      pos (by omega) p h j
    omega
  rintro ⟨hm,_⟩
  refine ⟨((36 : Nat) : ℝ),8,6,7,8,?_,by decide,by decide,by decide,by decide,?_⟩
  · exact_mod_cast (by decide : (1 : Nat) ≤ 36)
  unfold realWindowUnion
  rw [realWindow_phase _ _ (Nat.cast_nonneg _), Nat.floor_natCast, if_pos rfl]
  change n+1 ≤ (hitRow (windowUnion 36 60 [6,7,8]) 8).length ∧
    (windowUnion 36 60 [6,7,8]).length ≤ m
  have a : (hitRow (windowUnion 36 60 [6,7,8]) 8).length = 3 := by decide
  have b : (windowUnion 36 60 [6,7,8]).length = 6 := by decide
  omega

#print axioms real_three_row_exact

end Erdos650NineHit
