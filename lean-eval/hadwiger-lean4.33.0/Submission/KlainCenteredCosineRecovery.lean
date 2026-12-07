import Submission.KlainFiniteCosineHarmonicAction
import Submission.KlainCosineEdgeCases

open LeanEval.ConvexGeometry
open Filter MeasureTheory Set
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

noncomputable section

noncomputable def finiteDegreeEvenSphereCosineDensity
    (n cutoff : ℕ)
    (target : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :
    C(UnitSphere (n + 2), ℝ) :=
  (finiteDegreeEvenSphereCosineInverse n cutoff target).1

theorem sphereCosineOperator_finiteDegreeEvenSphereCosineDensity
    (n cutoff : ℕ)
    (target : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :
    sphereCosineOperator (n + 2)
        (finiteDegreeEvenSphereCosineDensity n cutoff target) =
      target.1 := by
  exact congrArg Subtype.val
    (finiteDegreeEvenSphereCosineEndomorphism_inverse_apply n cutoff target)

noncomputable def evenOrthogonalPowerSmoothedCosineTarget
    (n index : ℕ) (support : CenteredSublinearSupport (n + 2)) :
    finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2)
      (sphereOrbitDescentCutoff (n + 1) index) :=
  ⟨evenOrthogonalPowerSmoothedUnitSupport (n + 1) index support,
    evenOrthogonalPowerSmoothedUnitSupport_mem_finiteDegreeEven
      (n + 1) index support⟩

noncomputable def evenOrthogonalPowerSmoothedCosineDensity
    (n index : ℕ) (support : CenteredSublinearSupport (n + 2)) :
    C(UnitSphere (n + 2), ℝ) :=
  finiteDegreeEvenSphereCosineDensity n
    (sphereOrbitDescentCutoff (n + 1) index)
    (evenOrthogonalPowerSmoothedCosineTarget n index support)

theorem sphereCosineOperator_evenOrthogonalPowerSmoothedCosineDensity
    (n index : ℕ) (support : CenteredSublinearSupport (n + 2)) :
    sphereCosineOperator (n + 2)
        (evenOrthogonalPowerSmoothedCosineDensity n index support) =
      evenOrthogonalPowerSmoothedUnitSupport (n + 1) index support := by
  exact sphereCosineOperator_finiteDegreeEvenSphereCosineDensity n
    (sphereOrbitDescentCutoff (n + 1) index)
    (evenOrthogonalPowerSmoothedCosineTarget n index support)

theorem sphereCosineTransform_smul_nonnegative
    {ambient : ℕ} (density : C(UnitSphere ambient, ℝ))
    (scalar : ℝ) (hscalar : 0 ≤ scalar)
    (functional : StrongDual ℝ (E ambient)) :
    sphereCosineTransform density (scalar • functional) =
      scalar * sphereCosineTransform density functional := by
  rw [sphereCosineTransform, sphereCosineTransform, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with direction
  change |scalar * functional direction.1| * density direction =
    scalar * (|functional direction.1| * density direction)
  rw [abs_mul, abs_of_nonneg hscalar]
  ring

noncomputable def evenOrthogonalPowerSmoothedSupport
    (n index : ℕ) (support : CenteredSublinearSupport (n + 2)) :
    CenteredSublinearSupport (n + 2) :=
  (evenOrthogonalPowerKernel (n + 2) index).toOrthogonalAveragingKernel
    |>.averageSupport support

theorem evenOrthogonalPowerSmoothedSupport_eq_sphereCosineTransform
    (n index : ℕ) (support : CenteredSublinearSupport (n + 2))
    (functional : StrongDual ℝ (E (n + 2))) :
    evenOrthogonalPowerSmoothedSupport n index support functional =
      sphereCosineTransform
        (evenOrthogonalPowerSmoothedCosineDensity n index support) functional := by
  let density := evenOrthogonalPowerSmoothedCosineDensity n index support
  have hunit (direction : UnitSphere (n + 2)) :
      evenOrthogonalPowerSmoothedSupport n index support
          ((InnerProductSpace.toDual ℝ (E (n + 2))) direction.1) =
        sphereCosineTransform density
          ((InnerProductSpace.toDual ℝ (E (n + 2))) direction.1) := by
    have hoperator := congrArg (fun function : C(UnitSphere (n + 2), ℝ) =>
      function direction)
      (sphereCosineOperator_evenOrthogonalPowerSmoothedCosineDensity
        n index support)
    rw [sphereCosineOperator_eq_sphereCosineTransform] at hoperator
    exact hoperator.symm
  by_cases hzero : functional = 0
  · subst functional
    rw [(evenOrthogonalPowerSmoothedSupport n index support).map_zero]
    simp [sphereCosineTransform]
  · let vector : E (n + 2) :=
      (InnerProductSpace.toDual ℝ (E (n + 2))).symm functional
    have hvector : vector ≠ 0 := by
      intro hvectorZero
      apply hzero
      calc
        functional = (InnerProductSpace.toDual ℝ (E (n + 2))) vector :=
          ((InnerProductSpace.toDual ℝ (E (n + 2))).apply_symm_apply
            functional).symm
        _ = 0 := by rw [hvectorZero]; simp
    let directionVector : E (n + 2) := ‖vector‖⁻¹ • vector
    have hdirectionNorm : ‖directionVector‖ = 1 := by
      simp only [directionVector, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvector)
    let direction : UnitSphere (n + 2) :=
      ⟨directionVector, by
        rw [mem_sphere_zero_iff_norm]
        exact hdirectionNorm⟩
    have hfunctional :
        functional = ‖vector‖ •
          (InnerProductSpace.toDual ℝ (E (n + 2))) direction.1 := by
      rw [show direction.1 = ‖vector‖⁻¹ • vector by rfl, map_smul,
        ← (InnerProductSpace.toDual ℝ (E (n + 2))).apply_symm_apply functional,
        smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hvector), one_smul]
    rw [hfunctional,
      (evenOrthogonalPowerSmoothedSupport n index support).smul_nonnegative'
        ‖vector‖ (norm_nonneg vector),
      sphereCosineTransform_smul_nonnegative density ‖vector‖
        (norm_nonneg vector)]
    exact congrArg (fun value : ℝ => ‖vector‖ * value) (hunit direction)

noncomputable def orthogonalPowerSmoothedFiniteLpCosineDensity
    (n : ℕ) (vertices : Finset (E (n + 2)))
    (exponentIndex smoothingIndex : ℕ) : C(UnitSphere (n + 2), ℝ) :=
  evenOrthogonalPowerSmoothedCosineDensity n smoothingIndex
    (finiteLpCenteredSupport vertices exponentIndex)

theorem orthogonalPowerSmoothedFiniteLpBody_isSmoothCenteredCosine
    (n : ℕ) (vertices : Finset (E (n + 2)))
    (exponentIndex smoothingIndex : ℕ) :
    IsSmoothCenteredCosineBody
      (orthogonalPowerSmoothedFiniteLpBody
        vertices exponentIndex smoothingIndex) := by
  let support := finiteLpCenteredSupport vertices exponentIndex
  let density := orthogonalPowerSmoothedFiniteLpCosineDensity n vertices
    exponentIndex smoothingIndex
  rw [orthogonalPowerSmoothedFiniteLpBody,
    ← evenOrthogonalPowerKernel_averageSupport_body smoothingIndex support]
  change IsSmoothCenteredCosineBody
    (evenOrthogonalPowerSmoothedSupport n smoothingIndex support).body
  apply isSmoothCenteredCosineBody_of_density _ density ‖density‖
  · exact norm_nonneg density
  · intro direction
    have hnorm := density.norm_coe_le_norm direction
    rw [Real.norm_eq_abs] at hnorm
    nlinarith [neg_le_abs (density direction)]
  · intro functional
    rw [CenteredSublinearSupport.dualSupport_body]
    exact evenOrthogonalPowerSmoothedSupport_eq_sphereCosineTransform
      n smoothingIndex support functional

theorem finiteLpBody_isSmoothCenteredCosineApproximable
    (n : ℕ) (vertices : Finset (E (n + 2))) (exponentIndex : ℕ) :
    IsSmoothCenteredCosineApproximable
      (finiteLpBody vertices exponentIndex) := by
  refine ⟨fun smoothingIndex =>
      orthogonalPowerSmoothedFiniteLpBody
        vertices exponentIndex smoothingIndex, ?_, ?_⟩
  · intro smoothingIndex
    exact orthogonalPowerSmoothedFiniteLpBody_isSmoothCenteredCosine
      n vertices exponentIndex smoothingIndex
  · exact tendsto_orthogonalPowerSmoothedFiniteLpBody vertices exponentIndex

theorem regularizedFiniteLpBody_isSmoothCenteredCosineApproximable
    (n : ℕ) (vertices : Finset (E (n + 2))) (scale : ℝ≥0)
    (exponentIndex : ℕ) :
    IsSmoothCenteredCosineApproximable
      (finiteLpBody (regularizedVertices vertices scale) exponentIndex) :=
  finiteLpBody_isSmoothCenteredCosineApproximable n
    (regularizedVertices vertices scale) exponentIndex

theorem originSymmetric_isSmoothCenteredCosineApproximable_add_two
    (n : ℕ) (body : ConvexBody (E (n + 2)))
    (hsymmetric : negBody body = body) :
    IsSmoothCenteredCosineApproximable body := by
  obtain ⟨vertices, scales, indices, _hvertices, _hscales, _hspan, htendsto⟩ :=
    exists_regularizedFiniteLpBody_tendsto body hsymmetric
  apply IsSmoothCenteredCosineApproximable.tendsto _ htendsto
  intro index
  exact regularizedFiniteLpBody_isSmoothCenteredCosineApproximable n
    (vertices index) (scales index) (indices index)

theorem originSymmetric_isSmoothCenteredCosineApproximable
    {n : ℕ} (body : ConvexBody (E n)) (hsymmetric : negBody body = body) :
    IsSmoothCenteredCosineApproximable body := by
  rcases n with _ | n
  · exact originSymmetric_isSmoothCenteredCosineApproximable_zero body
  · rcases n with _ | n
    · exact originSymmetric_isSmoothCenteredCosineApproximable_one body hsymmetric
    · exact originSymmetric_isSmoothCenteredCosineApproximable_add_two
        n body hsymmetric

theorem normalizeSimpleValuation_originSymmetric_eq_zero
    {n : ℕ} (hlower : NormalizedSimpleClassification n)
    (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (body : ConvexBody (E (n + 1))) (hsymmetric : negBody body = body) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body = 0 :=
  normalizeSimpleValuation_smoothCenteredCosineApproximable_eq_zero
    hlower f hsimple body
      (originSymmetric_isSmoothCenteredCosineApproximable body hsymmetric)

end

end Submission
