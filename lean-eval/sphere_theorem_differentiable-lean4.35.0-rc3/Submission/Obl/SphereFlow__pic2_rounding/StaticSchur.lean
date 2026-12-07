import Submission.Obl.SphereFlow__pic2_rounding.StaticCurvature
import Submission.Obl.SphereFlow__pic2_rounding.SectionalTensor
import Submission.Obl.SphereFlow__pic2_rounding.AlternatingTensor
import Submission.Obl.SphereFlow__pic2_rounding.ScalarMean
import Submission.Obl.SphereFlow__pic2_rounding.StaticScalar

/-! Quantitative Schur from a static six-field Hessian bound. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- Pointwise sectional pinching and a raw curvature Hessian bound control
the gradient of the normalized scalar trace. -/
theorem static_schur_gradient_bound (hn : 3 ≤ Module.finrank ℝ E)
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hnear : ∀ x : M, ∃ q : ℝ, ∀ U V : Fields I M,
      ‖U x‖ = 1 → ‖V x‖ = 1 → inner ℝ (U x) (V x) = 0 →
      |rm cov U V V U x - q| ≤ ε)
    (hHess : ∀ X : Fin 6 → Fields I M, ∀ x, UnitFields X x →
      |staticRawDDR cov (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) x| ≤ C)
    (κ : Scalars I M)
    (htrace : ∀ (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M),
      (∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) →
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
        ∑ i, ∑ j, rm cov (e i) (e j) (e j) (e i) x)
    (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1) :
    |mvfderiv I κ x v| ≤ 140 * Real.sqrt (ε * C) := by
  have hnear' : ∀ y : M, ∃ q : ℝ, ∀ X : Fin 4 → Fields I M, UnitFields X y →
      |(staticCurvatureTensor cov htor hmet).eval X y - q * roundEvaluation X y| ≤ 6 * ε := by
    intro y
    obtain ⟨q, hq⟩ := hnear y
    exact ⟨q, fun X hX => rm_defect_bound_of_sectional cov htor hmet y hε q hq X hX⟩
  have hDD : ∀ X : Fin 6 → Fields I M, ∀ y, UnitFields X y →
      |(staticCurvatureDDTensor cov htor hmet).eval X y| ≤ C := by
    intro X y hX
    rw [staticCurvatureDDTensor_raw_apply]
    exact hHess X y hX
  have h := schur_gradient_of_curvature_jet_bounds cov hn htor hmet
    (staticCurvatureTensor cov htor hmet) (staticCurvatureDTensor cov htor hmet)
    (staticCurvatureDDTensor cov htor hmet)
    (staticCurvatureTensor_isDerivative cov htor hmet)
    (staticCurvatureDTensor_isDerivative cov htor hmet)
    (fun _ => rfl) hC hnear' hDD κ htrace x v hv
  have hsqrt : Real.sqrt ((6 * ε) * C) = Real.sqrt 6 * Real.sqrt (ε * C) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
  have hsix : Real.sqrt 6 ≤ (5 : ℝ) / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg (6 : ℝ)]
  rw [hsqrt] at h
  calc
    _ ≤ 56 * (Real.sqrt 6 * Real.sqrt (ε * C)) := h
    _ ≤ 140 * Real.sqrt (ε * C) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsix) (Real.sqrt_nonneg (ε * C))]

end Submission.Obl.SphereFlow__pic2_rounding
