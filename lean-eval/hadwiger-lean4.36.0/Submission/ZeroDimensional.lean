import Submission.Helpers

open LeanEval.ConvexGeometry
open scoped Classical

namespace Submission

instance convexBodyEZeroSubsingleton : Subsingleton (ConvexBody (E 0)) where
  allEq K L := by
    apply ConvexBody.ext
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨y, hy⟩ := L.nonempty
      simpa only [Subsingleton.elim x y] using hy
    · intro x hx
      obtain ⟨y, hy⟩ := K.nonempty
      simpa only [Subsingleton.elim x y] using hy

theorem isValuation_zero (f : ConvexBody (E 0) → ℝ) : IsValuation f := by
  refine ⟨continuous_of_discreteTopology, ?_, ?_, ?_⟩
  · intro A B C D _ _
    rw [Subsingleton.elim A C, Subsingleton.elim B D]
  · intro A B _ _
    exact congrArg f (Subsingleton.elim B A)
  · intro A B _ _
    exact congrArg f (Subsingleton.elim A B)

theorem valuations_zero_eq_top : valuations 0 = ⊤ := by
  ext f
  simp only [valuations, Submodule.mem_mk, Submodule.mem_top, iff_true]
  exact isValuation_zero f

theorem hadwiger_zero : Module.finrank ℝ (valuations 0) = 1 := by
  rw [valuations_zero_eq_top, finrank_top]
  letI : Fintype (ConvexBody (E 0)) := Fintype.ofSubsingleton default
  rw [Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_ofSubsingleton default

end Submission
