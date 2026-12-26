import F3Book.Fiber456SharpActual
import F3Book.Fiber456SharpShard0
import F3Book.Fiber456SharpShard1
import F3Book.Fiber456SharpShard2
import F3Book.Fiber456SharpShard3
import F3Book.Fiber456SharpShard4
import F3Book.Fiber456SharpShard5

namespace F3Book.Sharp456
open Finset

private theorem root_large : ∀ i : Fin 114, rootCheck (i.val+95) = false := by decide +kernel

theorem search_closed : search 5 0 [] 0 = false := by
  apply search_of_roots
  intro i hi
  by_cases h : i<95
  · interval_cases i
    · exact root_0
    · exact root_1
    · exact root_2
    · exact root_3
    · exact root_4
    · exact root_5
    · exact root_6
    · exact root_7
    · exact root_8
    · exact root_9
    · exact root_10
    · exact root_11
    · exact root_12
    · exact root_13
    · exact root_14
    · exact root_15
    · exact root_16
    · exact root_17
    · exact root_18
    · exact root_19
    · exact root_20
    · exact root_21
    · exact root_22
    · exact root_23
    · exact root_24
    · exact root_25
    · exact root_26
    · exact root_27
    · exact root_28
    · exact root_29
    · exact root_30
    · exact root_31
    · exact root_32
    · exact root_33
    · exact root_34
    · exact root_35
    · exact root_36
    · exact root_37
    · exact root_38
    · exact root_39
    · exact root_40
    · exact root_41
    · exact root_42
    · exact root_43
    · exact root_44
    · exact root_45
    · exact root_46
    · exact root_47
    · exact root_48
    · exact root_49
    · exact root_50
    · exact root_51
    · exact root_52
    · exact root_53
    · exact root_54
    · exact root_55
    · exact root_56
    · exact root_57
    · exact root_58
    · exact root_59
    · exact root_60
    · exact root_61
    · exact root_62
    · exact root_63
    · exact root_64
    · exact root_65
    · exact root_66
    · exact root_67
    · exact root_68
    · exact root_69
    · exact root_70
    · exact root_71
    · exact root_72
    · exact root_73
    · exact root_74
    · exact root_75
    · exact root_76
    · exact root_77
    · exact root_78
    · exact root_79
    · exact root_80
    · exact root_81
    · exact root_82
    · exact root_83
    · exact root_84
    · exact root_85
    · exact root_86
    · exact root_87
    · exact root_88
    · exact root_89
    · exact root_90
    · exact root_91
    · exact root_92
    · exact root_93
    · exact root_94
  · have hh := root_large ⟨i-95,by omega⟩
    change rootCheck (i-95+95)=false at hh
    rw [show i-95+95=i by omega] at hh
    exact hh

/-- Sharp upper bound for the abstract 4,5,6 separated sum-difference inventory. -/
theorem fiber_456_at_most13 {L R T : Finset ℕ} {E : Finset (ℕ×ℕ)}
    (hE : E ⊆ L ×ˢ R) (sep : ∀ a∈L, ∀ r∈R, a<r)
    (inj : ∀ e∈E, ∀ e'∈E, e.2-e.1=e'.2-e'.1 → e=e')
    (sums : ∀ e∈E, e.1+e.2∈T)
    (hl : L.card=4) (hm : T.card=5) (hr : R.card=6) : E.card ≤ 13 :=
  fiber_456_at_most13_of_closed search_closed hE sep inj sums hl hm hr

#print axioms search_closed
#print axioms fiber_456_at_most13
#print axioms sharp_witness
end F3Book.Sharp456
