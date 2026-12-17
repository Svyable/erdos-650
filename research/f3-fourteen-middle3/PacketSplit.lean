import ColorGrouped
import PacketColor

set_option autoImplicit false
namespace PacketRanks
open Finset

/-- A split covers both possible decisions on a block. A clash need
only be derived for a subset of the blocks forced on that branch. -/
inductive SplitCertificate (n T : ℕ) : Family → List Block → Prop where
  | small {chosen pool} :
      chosen.card + pool.length < T → SplitCertificate n T chosen pool
  | color {chosen pool C} (r : List (Block × ℕ)) :
      r.map Prod.fst = pool → checkColor C r = true →
      chosen.card + C < T → SplitCertificate n T chosen pool
  | clash {chosen pool core} :
      core ⊆ chosen → Clash n core → SplitCertificate n T chosen pool
  | split {chosen b pool} :
      SplitCertificate n T chosen (pool.filter (· ≠ b)) →
      SplitCertificate n T (insert b chosen) (pool.filter (compatible b)) →
      SplitCertificate n T chosen pool

/-- The producer is untrusted: each proof tree exhausts all extensions. -/
theorem SplitCertificate.sound {n L H T : ℕ} {strict : Bool}
    {S chosen : Family} {pool : List Block}
    (cert : SplitCertificate n T chosen pool)
    (s : Search n L H strict T S) (h : chosen ⊆ S)
    (cover : ∀ b ∈ S, b ∈ chosen ∨ b ∈ pool) : Clash n S := by
  induction cert with
  | @small chosen pool bound =>
    have sub : S ⊆ chosen ∪ pool.toFinset := by
      intro b hb
      simpa using cover b hb
    have count := s.count
    have t₁ := card_le_card sub
    have t₂ := card_union_le chosen pool.toFinset
    have t₃ := List.toFinset_card_le pool
    omega
  | clash sub bad =>
    exact bad.mono (fun _ hk => h (sub hk))
  | @color chosen pool C r cv ok bound =>
    classical
    let U := S \ chosen
    have supported (b : U) : ∃ c, (b.val,c) ∈ r := by
      obtain ⟨hs,hn⟩ := mem_sdiff.mp b.property
      have m := (cover _ hs).resolve_left hn
      rw [← cv] at m
      obtain ⟨⟨x,c⟩,hm,e⟩ := List.mem_map.mp m
      cases e
      exact ⟨c,hm⟩
    choose f hf using supported
    have certificate (b : U) := List.all_eq_true.mp ok _ (hf b)
    have lim (b : U) : f b < C :=
      of_decide_eq_true ((Bool.and_eq_true_iff.mp (certificate b)).1)
    let g : U → ↥(Finset.range C) := fun b => ⟨f b,mem_range.mpr (lim b)⟩
    have inj : Function.Injective g := by
      intro b d e
      have same : f b = f d := congrArg Subtype.val e
      have q := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (certificate b)).2) _ (hf d)
      by_cases ne : b.val = d.val
      · exact Subtype.ext ne
      · have comp := s.compatible (mem_sdiff.mp b.property).1 (mem_sdiff.mp d.property).1 ne
        simp [same,ne,comp] at q
    have limU : U.card ≤ C := by
      simpa using (Finset.card_le_card_of_injective inj)
    have equation : U.card + chosen.card = S.card := card_sdiff_add_card_eq_card h
    have := s.count
    omega
  | @split chosen b pool omitCert takeCert ihOmit ihTake =>
    by_cases hb : b ∈ S
    · apply ihTake (insert_subset hb h)
      intro d hd
      by_cases e : b = d
      · exact .inl (e ▸ mem_insert_self _ _)
      rcases cover d hd with hm | ht
      · exact .inl (mem_insert_of_mem hm)
      · exact .inr (List.mem_filter.mpr ⟨ht,s.compatible hb hd e⟩)
    · apply ihOmit h
      intro d hd
      rcases cover d hd with hm | ht
      · exact .inl hm
      · exact .inr (List.mem_filter.mpr ⟨ht, by
          apply decide_eq_true
          intro e
          exact hb (e ▸ hd)⟩)

theorem SplitCertificate.colorZip {n T C : ℕ} {chosen : Family}
    {pool : List Block} (colors : List ℕ)
    (cv : (pool.zip colors).map Prod.fst = pool)
    (ok : checkGrouped C (pool.zip colors) = true) (bound : chosen.card + C < T) :
    SplitCertificate n T chosen pool := .color _ cv (checkColor_of_grouped ok) bound

theorem SplitCertificate.excludes {n L H T : ℕ} {strict : Bool} {S : Family}
    (cert : SplitCertificate n T ∅ (enum n L H strict))
    (s : Search n L H strict T S) : Clash n S :=
  cert.sound s (empty_subset _) (fun b hb => .inr (mem_enum_of_shape (s.shape b hb)))

#print axioms SplitCertificate.sound
#print axioms SplitCertificate.excludes
end PacketRanks
