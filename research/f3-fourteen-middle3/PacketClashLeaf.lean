import PacketSplit

set_option autoImplicit false
namespace PacketRanks

/-- Two consecutive APs produce an equal pair of long gaps. If either
gap is also the second half of another AP, an occupied first seam
may force an equality of distinct first-seam gaps. -/
theorem twoStepSeamClash {n : ℕ} {S : Family} {i u t j a : ℕ}
    (p : Triple S i u t) (q : Triple S u t j) (r : Triple S a u j)
    (f : First S i t) (g : First S a u) (hne : (i,t) ≠ (a,u)) :
    Clash n S :=
  .left (.trans (.swap (.trans (.ap p) (.ap q))) (.symm (.ap r))) f g hne

private def wide : Block := ⟨2,8,11,2,8,11⟩
private def medium : Block := ⟨2,5,8,5,8,9⟩
private def short : Block := ⟨1,5,9,1,5,9⟩

private def seamCore : Family := {wide,medium,short}

/-- A whole-packet candidate on profile (13,3,9,false) already fails
on these three forced blocks; the unforced pool is immaterial. -/
theorem medium_seam_leaf {T : ℕ} {pool : List Block} :
    SplitCertificate 13 T seamCore pool := by
  apply SplitCertificate.clash (core := seamCore) (fun _ h => h)
  exact twoStepSeamClash
    ⟨medium, by decide, .inl ⟨rfl,rfl,rfl⟩⟩
    ⟨medium, by decide, .inr ⟨rfl,rfl,rfl⟩⟩
    ⟨short, by decide, .inl ⟨rfl,rfl,rfl⟩⟩
    ⟨wide, by decide, rfl,rfl⟩
    ⟨short, by decide, rfl,rfl⟩
    (by decide)

example : compatible wide medium = true ∧ compatible wide short = true ∧
    compatible medium short = true := by decide

#print axioms twoStepSeamClash
#print axioms medium_seam_leaf
end PacketRanks
