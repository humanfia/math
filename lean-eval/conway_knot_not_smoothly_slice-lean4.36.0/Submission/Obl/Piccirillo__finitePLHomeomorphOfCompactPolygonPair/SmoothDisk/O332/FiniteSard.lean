import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Module
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.small_exceptional_union, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSard.lean:11-18, lib 73afa41051ce.
theorem small_exceptional_union {B C : Set A}
    (hB : B = ∅ ∨ dimH B < finrank ℝ A) (hC : C = ∅ ∨ dimH C < finrank ℝ A) :
    B ∪ C = ∅ ∨ dimH (B ∪ C) < finrank ℝ A := by
  rcases hB with hB | hB
  · simpa only [hB, empty_union] using hC
  rcases hC with hC | hC
  · exact Or.inr (by simpa only [hC, union_empty] using hB)
  · exact Or.inr (by rw [dimH_union]; exact max_lt hB hC)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.dense_compl_iUnion_of_dimH_lt, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSard.lean:20-39, lib 73afa41051ce.
/-- Adapted and generalized from workspace o273/x0477,
`hs_level_loop_theorem_smooth_neat_surface_disk/Transverse.lean`. -/
theorem dense_compl_iUnion_of_dimH_lt {ι : Type*} [Finite ι] (s : ι → Set A)
    (hs : ∀ i, s i = ∅ ∨ dimH (s i) < finrank ℝ A) : Dense (⋃ i, s i)ᶜ := by
  by_cases hall : ∀ i, s i = ∅
  · simp [hall]
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
    have hpos : (0 : ENNReal) < finrank ℝ A := by
      rcases hs i₀ with h | h
      · exact (hi₀ h).elim
      · exact lt_of_le_of_lt zero_le h
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_iUnion]
    have : Nonempty ι := ⟨i₀⟩
    rw [Finite.ciSup_lt_iff]
    intro i
    rcases hs i with h | h
    · rw [h, dimH_empty]
      exact hpos
    · exact h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
