-- Adapted from: here:o007
import Submission.Lib.NormalizedDilation.Continuity

/-!
The laws with fixed exponential-Haar base and uniform colour rank marginals form
a compact space. Doubling acts by a homeomorphism whose inverse iterates are
the prescribed dyadic dilations.
-/

open Set MeasureTheory Function TopologicalSpace

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

variable {h : Measure Phase} [IsProbabilityMeasure h]

theorem scaledLaw_comp {s t : ℝ} (ht : 0 < t) (hs : 0 < s) (P : normalized h) :
    scaledLaw hs (scaledLaw ht P) = scaledLaw (mul_pos ht hs) P := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  have := probability_reweighted P.property.1 ht
  exact rescale_rescale ht _

theorem scaledLaw_one (P : normalized h) : scaledLaw zero_lt_one P = P := by
  exact Subtype.ext (ProbabilityMeasure.toMeasure_injective (rescale_one P.property.2))

private theorem scaledLaw_inverse {s t : ℝ} (ht : 0 < t) (hs : 0 < s) (hst : t*s = 1)
    (P : normalized h) : scaledLaw hs (scaledLaw ht P) = P := by
  rw [scaledLaw_comp]
  simpa only [hst] using scaledLaw_one P

/-- Shrinking the exponential scale is continuous. Its algebraic inverse is
doubling, so compactness gives continuity in the other direction as well. -/
noncomputable def dyadicHomeomorph (h : Measure Phase) [IsProbabilityMeasure h] :
    normalized h ≃ₜ normalized h := by
  have : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure Entry
  have : CompactSpace (normalized h) := isCompact_iff_compactSpace.mp (isCompact_normalized h)
  let e : normalized h ≃ normalized h :=
    { toFun := scaledLaw (show 0 < (2 : ℝ)⁻¹ by norm_num)
      invFun := scaledLaw (show 0 < (2 : ℝ) by norm_num)
      left_inv := scaledLaw_inverse _ _ (by norm_num)
      right_inv := scaledLaw_inverse _ _ (by norm_num) }
  have he : Continuous e := continuous_scaledLaw (show 0 < (2 : ℝ)⁻¹ by norm_num) (by norm_num)
  exact he.homeoOfEquivCompactToT2.symm

theorem dyadicHomeomorph_apply (P : normalized h) :
    ((dyadicHomeomorph h P).val : Measure Entry) = dilate 2 P.val := rfl

theorem dyadicHomeomorph_inverse_iterate (P : normalized h) (k : ℕ) :
    ((((dyadicHomeomorph h).symm)^[k] P).val : Measure Entry) = dilate ((2 : ℝ)⁻¹ ^ k) P.val := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (rescale_one P.property.2).symm
  | succ k ih =>
    rw [iterate_succ_apply']
    change rescale (2 : ℝ)⁻¹ _ = rescale _ _
    rw [ih, ← show rescale ((2 : ℝ)⁻¹ ^ k) P.val = dilate ((2 : ℝ)⁻¹ ^ k) P.val from rfl]
    have ht : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
    have := probability_reweighted P.property.1 ht
    rw [rescale_rescale ht, pow_succ]

theorem exists_normalized_dyadic_dynamics (h : Measure Phase) [IsProbabilityMeasure h] :
    IsCompact (normalized h) ∧ ∃ T : normalized h ≃ₜ normalized h,
      (∀ P : normalized h, ((T P).val : Measure Entry) = dilate 2 P.val) ∧
      ∀ (P : normalized h) (k : ℕ),
        (((T.symm)^[k] P).val : Measure Entry) = dilate ((2 : ℝ)⁻¹ ^ k) P.val :=
  ⟨isCompact_normalized h, dyadicHomeomorph h, dyadicHomeomorph_apply, dyadicHomeomorph_inverse_iterate⟩

end Submission.Lib.NormalizedDilation
