import Std
namespace FirstFailure
-- An edge is between consecutive hits of a label, not consecutive union marks.
structure Label (N : Int) where
  d : Int
  pos : 0 < d
  bound : d ≤ N
  hit : Int → Prop
  shift : ∀ x, hit x ↔ hit (x+d)

variable {N x y : Int}
def Edge (L : Label N) (x y : Int) : Prop :=
  0 < x ∧ y < 3*N ∧ L.hit x ∧ y = x+L.d

theorem continuation (L : Label N) (h : Edge L x y) :
    x < y ∧ y-x ≤ N ∧ ¬(x ≤ N ∧ 2*N < y) ∧
    ((x ≤ N ∧ 2*x-y ≤ 0) ∨ Edge L (2*x-y) x) ∧
    (((2*N < y ∨ (x = N ∧ y = 2*N)) ∧ 3*N ≤ 2*y-x) ∨ Edge L y (2*y-x)) := by
  obtain ⟨hx,hy,mem,eq⟩ := h
  have := L.pos
  have hb := L.bound
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · by_cases hp : 2*x-y ≤ 0
    · left; omega
    · right
      refine ⟨by omega, by omega, (L.shift _).mpr ?_, by omega⟩
      rwa [show 2*x-y+L.d = x by omega]
  · by_cases hs : 3*N ≤ 2*y-x
    · left; omega
    · right
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [eq]
      exact (L.shift x).mp mem

theorem unique_gap (A B : Label N) (ha : Edge A x y) (hb : Edge B x y) :
    A.d = B.d := by
  have := ha.2.2.2
  have he := hb.2.2.2
  omega

theorem owner_incidence (L : Label N) (hx : 0 < x) (hy : x < 3*N) (mem : L.hit x) :
    (x ≤ N → Edge L x (x+L.d)) ∧ (N < x → Edge L (x-L.d) x) := by
  have := L.pos
  have hb := L.bound
  constructor
  · intro h
    exact ⟨hx, by omega, mem, rfl⟩
  · intro h
    refine ⟨by omega, hy, (L.shift _).mpr ?_, by omega⟩
    rwa [Int.sub_add_cancel]
#print axioms continuation
#print axioms unique_gap
#print axioms owner_incidence

def lattice (o d : Int) (p : 0 < d) (b : d ≤ N) : Label N where
  d := d
  pos := p
  bound := b
  hit t := (o+t)%d = 0
  shift t := by rw [← Int.add_assoc, Int.add_emod_right]

def lastHit (o d c : Int) := c - (o+c)%d

theorem cut (o d c : Int) (p : 0 < d) :
    (o+lastHit o d c)%d = 0 ∧ lastHit o d c ≤ c ∧ c < lastHit o d c+d ∧
    ∀ t, (o+t)%d = 0 → t ≤ c → c < t+d → t = lastHit o d c := by
  have hn := Int.emod_nonneg (o+c) (by omega : d ≠ 0)
  have hb := Int.emod_lt_of_pos (o+c) p
  unfold lastHit
  refine ⟨?_, by omega, by omega, ?_⟩
  · rw [← Int.add_sub_assoc, Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]
  · intro t ht h₁ h₂
    have e : (o+c)%d = c-t := by
      rw [show o+c = (o+t)+(c-t) by omega, Int.add_emod, ht, Int.zero_add,
        Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem two_cuts (o d : Int) (p : 0 < d) (b : d ≤ N) :
    let u := lastHit o d N
    let v := lastHit o d (2*N)
    Edge (lattice o d p b) u (u+d) ∧ u ≤ N ∧ N < u+d ∧ u+d ≤ 2*N ∧
    N < v ∧ v ≤ 2*N ∧ 2*N < v+d ∧
    (Edge (lattice o d p b) v (v+d) ∨ (d = N ∧ u = N ∧ v = 2*N)) := by
  obtain ⟨h,i,j,_⟩ := cut o d N p
  obtain ⟨k,l,m,uniq⟩ := cut o d (2*N) p
  dsimp only
  refine ⟨⟨by omega, by omega, h, rfl⟩, i, j, by omega, by omega, l, m, ?_⟩
  by_cases e : lastHit o d (2*N)+d < 3*N
  · exact Or.inl ⟨by omega,e,k,rfl⟩
  · have dn : d = N := by omega
    have hv : lastHit o d (2*N) = 2*N := by omega
    rw [hv, show o+2*N = o+N+d by omega, Int.add_emod_right] at k
    exact Or.inr ⟨dn, ((cut o d N p).2.2.2 N k (by omega) (by omega)).symm, hv⟩
#print axioms cut
#print axioms two_cuts
end FirstFailure
