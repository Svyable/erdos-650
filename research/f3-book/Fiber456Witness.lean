import F3Book.Fiber456Window
import Mathlib.Data.Fin.VecNotation

/-! An actual common-origin realization of the thirteen-cell sharp
separated inventory. The large translation is a CRT witness; no large
window is enumerated. Each row is verified by its exact center quotient
and the two neighboring excluded multiples. -/
namespace F3Book.Sharp456Window
open Finset

private def A : ℕ := 61361440228289948084001878160787342212453418670266468890723658912250509885478587174
private def N : ℕ := 2386231
private def d : Fin 13 → ℕ := ![2330791,2335411,2340031,2344651,2349271,2353891,2358511,2363131,2367751,2372371,2376991,2381611,2386231]
private def b : Fin 13 → ℕ := ![61361440228289948084001878160787342212453418670266468890723658912250509885482123785,61361440228289948084001878160787342212453418670266468890723658912250509885482128405,61361440228289948084001878160787342212453418670266468890723658912250509885482133025,61361440228289948084001878160787342212453418670266468890723658912250509885482109925,61361440228289948084001878160787342212453418670266468890723658912250509885482105305,61361440228289948084001878160787342212453418670266468890723658912250509885482109925,61361440228289948084001878160787342212453418670266468890723658912250509885482105305,61361440228289948084001878160787342212453418670266468890723658912250509885482109925,61361440228289948084001878160787342212453418670266468890723658912250509885482133025,61361440228289948084001878160787342212453418670266468890723658912250509885482128405,61361440228289948084001878160787342212453418670266468890723658912250509885482123785,61361440228289948084001878160787342212453418670266468890723658912250509885482128405,61361440228289948084001878160787342212453418670266468890723658912250509885482133025]
private def q : Fin 13 → ℕ := ![26326444639733870640482942555032751633438355764316263830915624314771470237135,26274364652855513690738751406406556367360356986528910282054704252163970232855,26222490312431736196658026394003900893814406163963840175930856861405045439775,26170820402818990154185794884094623128326313242468268791698064621238090396175,26119353717936307937228986422080442065838048769284798940064240742021890997455,26068089061171459546768256542374877261714080503416032811512367782641808769175,26017025245288212810541005812899470137070981933205513517097719244154684835255,25966161092334681439159267159030685227544904903818903349295345417689713302175,25915495433552746080141821568563308478152229128090947439457805703492685626775,25865027109288533742826007467123541053424366876119489274958958321548573088055,25814754968903941194561476320603377216175163755464984465958709524878516530135,25764677870689188152054167603688151512758976453445364877271585877059901841855,25714794681776386311300908487395957144322330348682281342721496331348687484775]
private def S : Finset ℕ := univ.image d
private def L : Finset ℕ := {61361440228289948084001878160787342212453418670266468890723658912250509885479746794,61361440228289948084001878160787342212453418670266468890723658912250509885479756034,61361440228289948084001878160787342212453418670266468890723658912250509885479765274,61361440228289948084001878160787342212453418670266468890723658912250509885479792994}
private def C : Finset ℕ := {61361440228289948084001878160787342212453418670266468890723658912250509885482105305,61361440228289948084001878160787342212453418670266468890723658912250509885482109925,61361440228289948084001878160787342212453418670266468890723658912250509885482123785,61361440228289948084001878160787342212453418670266468890723658912250509885482128405,61361440228289948084001878160787342212453418670266468890723658912250509885482133025}
private def R : Finset ℕ := {61361440228289948084001878160787342212453418670266468890723658912250509885484454576,61361440228289948084001878160787342212453418670266468890723658912250509885484463816,61361440228289948084001878160787342212453418670266468890723658912250509885484473056,61361440228289948084001878160787342212453418670266468890723658912250509885484500776,61361440228289948084001878160787342212453418670266468890723658912250509885484510016,61361440228289948084001878160787342212453418670266468890723658912250509885484519256}
private def M : Finset ℕ := L ∪ C ∪ R

private theorem row_data : ∀ i : Fin 13,
    0 < d i ∧ d i ≤ N ∧ 2 ≤ q i ∧ b i = d i * q i ∧
    A < b i - d i ∧ b i + d i < A + 3*N ∧
    b i ≤ A + 2*d i ∧ A + 3*N ≤ b i + 2*d i ∧
    A+N < b i ∧ b i ≤ A+2*N ∧ b i-d i ≤ A+N ∧
    A+2*N < b i+d i := by decide +kernel

/-- Three exact consecutive multiples are all the multiples in the open window.
Both excluded neighboring multiples are allowed to coincide with the endpoints. -/
theorem row_exact {a n s c h : ℕ} (hs : 0<s) (hh : 2≤h)
    (hc : c=s*h) (lo : a<c-s) (hi : c+s<a+3*n)
    (prev : c≤a+2*s) (next : a+3*n≤c+2*s) (m : ℕ) :
    (a<m ∧ m<a+3*n ∧ s∣m) ↔ (m=c-s ∨ m=c ∨ m=c+s) := by
  have hp : s*(h-1)+s=c := by
    have e := congrArg (fun j : ℕ => s*j) (show h-1+1=h by omega)
    rw [Nat.mul_add, Nat.mul_one, ←hc] at e
    exact e
  have hp2 : s*(h-2)+2*s=c := by
    have e := congrArg (fun j : ℕ => s*j) (show h-2+2=h by omega)
    rw [Nat.mul_add, ←hc, Nat.mul_comm s 2] at e
    exact e
  have hn : s*(h+1)=c+s := by rw [Nat.mul_add,Nat.mul_one,←hc]
  have hn2 : s*(h+2)=c+2*s := by rw [Nat.mul_add,←hc,Nat.mul_comm s 2]
  have hprev : s*(h-1)=c-s := by omega
  constructor
  · rintro ⟨ml,mh,j,rfl⟩
    have jl : h-2<j := by
      by_contra e
      have he := Nat.mul_le_mul_left s (show j≤h-2 by omega)
      omega
    have jh : j<h+2 := by
      by_contra e
      have he := Nat.mul_le_mul_left s (show h+2≤j by omega)
      omega
    have cases : j=h-1 ∨ j=h ∨ j=h+1 := by omega
    rcases cases with rfl|rfl|rfl
    · exact Or.inl hprev
    · exact Or.inr (Or.inl hc.symm)
    · exact Or.inr (Or.inr hn)
  · rintro (rfl|rfl|rfl)
    · exact ⟨lo,by omega,⟨h-1,hprev.symm⟩⟩
    · exact ⟨by omega,by omega,⟨h,hc⟩⟩
    · exact ⟨by omega,hi,⟨h+1,hn.symm⟩⟩

private theorem row_nat (i : Fin 13) (m : ℕ) :
    (A<m ∧ m<A+3*N ∧ d i∣m) ↔ (m=b i-d i ∨ m=b i ∨ m=b i+d i) := by
  obtain ⟨hs,_,hq,hb,hl,hh,hp,hn,_,_,_,_⟩ := row_data i
  exact row_exact hs hq hb hl hh hp hn m

private theorem union_rows : M = (univ : Finset (Fin 13)).biUnion
    (fun i => {b i-d i,b i,b i+d i}) := by decide +kernel

private theorem actual_window : Window (A : ℝ) N S M := by
  refine ⟨by norm_num [A],?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact ⟨(row_data i).1,(row_data i).2.1⟩
  · intro m
    rw [union_rows,mem_biUnion]
    constructor
    · rintro ⟨i,_,hi⟩
      have h := (row_nat i m).mpr (by simpa only [mem_insert,mem_singleton] using hi)
      exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1,d i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,h.2.2⟩
    · rintro ⟨hl,hh,s,hs,hd⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      have h := (row_nat i m).mp ⟨by exact_mod_cast hl,by exact_mod_cast hh,hd⟩
      exact ⟨i,mem_univ _,by simpa only [mem_insert,mem_singleton] using h⟩

private theorem every_single (i : Fin 13) : CenterSingle (A : ℝ) N (d i) (b i) := by
  obtain ⟨hs,_,hq,hb,hl,hh,hp,hn,hml,hmh,hpl,hnr⟩ := row_data i
  refine ⟨⟨q i,hb⟩,by exact_mod_cast hml,by exact_mod_cast hmh,?_,?_⟩
  · intro m dm lo hi
    have hmlo : A+N<m := by exact_mod_cast lo
    have hmhi : m≤A+2*N := by exact_mod_cast hi
    have np : 0<N := by decide
    rcases (row_nat i m).mp ⟨by omega,by omega,dm⟩ with rfl|eq|rfl
    · omega
    · exact eq
    · omega
  · rintro ⟨_,he⟩
    have e : b i = A+2*N := by exact_mod_cast he
    have strict : ∀ j : Fin 13, b j < A+2*N := by decide +kernel
    exact (Nat.ne_of_lt (strict i)) e

private theorem left_table : M.filter (fun m => m≤A+N) = L := by decide +kernel
private theorem mid_table : M.filter (fun m => A+N<m ∧ m≤A+2*N) = C := by decide +kernel
private theorem right_table : M.filter (fun m => A+2*N<m) = R := by decide +kernel

private theorem left_real : leftBand (A : ℝ) N M = L := by
  classical
  rw [←left_table]
  ext m
  simp only [leftBand,mem_filter]
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm,by exact_mod_cast h⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm,by exact_mod_cast h⟩

private theorem mid_real : midBand (A : ℝ) N M = C := by
  classical
  rw [←mid_table]
  ext m
  simp only [midBand,mem_filter]
  constructor
  · rintro ⟨hm,h1,h2⟩
    exact ⟨hm,by exact_mod_cast h1,by exact_mod_cast h2⟩
  · rintro ⟨hm,h1,h2⟩
    exact ⟨hm,by exact_mod_cast h1,by exact_mod_cast h2⟩

private theorem right_real : rightBand (A : ℝ) N M = R := by
  classical
  rw [←right_table]
  ext m
  simp only [rightBand,mem_filter]
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm,by exact_mod_cast h⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm,by exact_mod_cast h⟩

/-- The sharp thirteen-row bound is actually attained in the exact open 3N
common-origin window, with all rows center-single. This is not a deficient family. -/
theorem sharp_actual_witness :
    ∃ (x : ℝ) (n : ℕ) (s m : Finset ℕ),
      Window x n s m ∧ s.card=13 ∧ m.card=15 ∧
      (leftBand x n m).card=4 ∧ (midBand x n m).card=5 ∧ (rightBand x n m).card=6 ∧
      (∀ z∈s, ∃ c, CenterSingle x n z c) := by
  refine ⟨(A : ℝ),N,S,M,actual_window,by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  · rw [left_real]; decide +kernel
  · rw [mid_real]; decide +kernel
  · rw [right_real]; decide +kernel
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ⟨b i,every_single i⟩

#print axioms row_exact
#print axioms sharp_actual_witness
end F3Book.Sharp456Window
