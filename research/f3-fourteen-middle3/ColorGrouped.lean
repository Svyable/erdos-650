import PacketColor

set_option autoImplicit false
namespace PacketRanks

/-- Only evaluate incompatibility inside one color class at a time. -/
def checkGrouped (C : ℕ) (rows : List (Block × ℕ)) : Bool :=
  rows.all (fun x => decide (x.2 < C)) &&
    (List.range C).all fun c =>
      let row := (rows.filter fun x => x.2 == c).map Prod.fst
      row.all fun b => row.all fun d => decide (b = d) || !(compatible b d)

theorem checkColor_of_grouped {C : ℕ} {rows : List (Block × ℕ)}
    (h : checkGrouped C rows = true) : checkColor C rows = true := by
  obtain ⟨bounds, group⟩ := Bool.and_eq_true_iff.mp h
  apply List.all_eq_true.mpr
  intro x hx
  have bx := List.all_eq_true.mp bounds x hx
  apply Bool.and_eq_true_iff.mpr
  refine ⟨bx,List.all_eq_true.mpr ?_⟩
  intro y hy
  by_cases he : x.2 = y.2
  · have hr : x.2 ∈ List.range C := List.mem_range.mpr (of_decide_eq_true bx)
    have hc := List.all_eq_true.mp group x.2 hr
    let row := (rows.filter fun z => z.2 == x.2).map Prod.fst
    have mx : x.1 ∈ row := List.mem_map.mpr
      ⟨x, List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩
    have my : y.1 ∈ row := List.mem_map.mpr
      ⟨y, List.mem_filter.mpr ⟨hy, by simp [he]⟩, rfl⟩
    have k := List.all_eq_true.mp (List.all_eq_true.mp hc x.1 mx) y.1 my
    simpa [he] using k
  · simp [he]

#print axioms checkColor_of_grouped
end PacketRanks
