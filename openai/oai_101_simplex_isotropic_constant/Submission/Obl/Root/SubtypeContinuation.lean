import Submission.Obl.Root.NormalizationContinuation

open Set
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root
open Submission.Lib.GaussianTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuation with the parameter and positive cone encoded as subtypes. -/
theorem exists_zero_positive_homotopy
    (F : Icc (0 : ℝ) 1 × PositiveMatrix ι → selfAdjoint (Matrix ι ι ℝ))
    (hF : Continuous F)
    (hinit : ∀ P, F (⟨0, by simp⟩, P) = selfAdjointCFC inverseGaussianHazard P.val)
    {K : Set (PositiveMatrix ι)} (hK : IsCompact K)
    (hzero : ∀ t P, F (t, P) = 0 → P ∈ K) :
    ∃ P, F (⟨1, by simp⟩, P) = 0 := by
  letI := finiteDimensional_selfAdjointMatrix (ι := ι)
  let τ : ℝ → Icc (0 : ℝ) 1 := fun t =>
    ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτ : Continuous τ :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let G := fun t A => F (τ t, gaussianHazardHomeomorph (ι := ι) A)
  have hG : Continuous (fun p : ℝ × selfAdjoint (Matrix ι ι ℝ) => G p.1 p.2) :=
    hF.comp ((hτ.comp continuous_fst).prodMk
      (gaussianHazardHomeomorph.continuous.comp continuous_snd))
  have hG0 (A) : G 0 A = A := by
    have hτ0 : τ 0 = ⟨0, by simp⟩ := by
      apply Subtype.ext
      simp [τ]
    change F (τ 0, gaussianHazardHomeomorph A) = A
    rw [hτ0, hinit]
    exact gaussianHazardHomeomorph.symm_apply_apply A
  obtain ⟨R, _, hbound⟩ :=
    (hK.image (gaussianHazardHomeomorph (ι := ι)).symm.continuous).isBounded.exists_pos_norm_lt
  have hb (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) (A : selfAdjoint (Matrix ι ι ℝ))
      (he : G t A = 0) : ‖A‖ ≤ R := by
    apply (hbound A ?_).le
    exact ⟨gaussianHazardHomeomorph A, hzero (τ t) _ he,
      gaussianHazardHomeomorph.symm_apply_apply A⟩
  obtain ⟨A, hA⟩ := BoxHomotopy.exists_zero_of_continuous_homotopy G hG.continuousOn hG0 R hb
  refine ⟨gaussianHazardHomeomorph A, ?_⟩
  simpa [G, τ] using hA

end Submission.Obl.Root
