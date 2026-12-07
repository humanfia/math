-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curve/VelocityScaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/RegularizedEquality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ParabolicScaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/ParabolicScaling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curve.Reparametrization
import Submission.DG.Bundle.TangentSpace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Scaling.Parabolic
import Mathlib.Basic.Real.Pointwise
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curve/VelocityScaling.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_comp_mul_apply_one
    (alpha : Real → M) (c : Real) (hc : c ≠ 0) (s : Real) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun r => alpha (c * r)) s) (1 : ℝ) =
      c • (mfderiv 𝓘(ℝ, ℝ) I alpha (c * s)) (1 : ℝ) := by
  by_cases halpha :
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha (c * s)
  · let A : TangentSpace (modelWithCornersSelf Real Real) s →L[Real]
        TangentSpace (modelWithCornersSelf Real Real) (c * s) :=
      modelLinearMapToTangent
        (x := s) (y := c * s) (A := c • ContinuousLinearMap.id Real Real)
    have hscaleM : HasMFDerivAt (modelWithCornersSelf Real Real)
        (modelWithCornersSelf Real Real) (fun r : Real => c * r) s A := by
      exact HasFDerivAt.hasMFDerivAt_model
        ((hasFDerivAt_id s).const_mul c)
    have hcomp := halpha.hasMFDerivAt.comp s hscaleM
    have hmodel := congrArg tangentLinearMapToModel hcomp.mfderiv
    rw [tangentLinearMapToModel_comp] at hmodel
    have hA : tangentLinearMapToModel A =
        c • ContinuousLinearMap.id Real Real := by
      exact tangentLinearMapToModel_modelLinearMapToTangent
    rw [hA] at hmodel
    have happ := congrArg (fun L : Real →L[Real] E => L 1) hmodel
    have hfun : (alpha ∘ fun r : Real => c * r) =
        (fun r : Real => alpha (c * r)) := by
      rfl
    rw [hfun] at happ
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := I) (alpha (c * s))).injective
    simpa only [tangentLinearMapToModel_apply,
      tangentSpaceModelContinuousLinearEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_symm_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      Function.comp_apply, smul_apply, id_eq, map_smul] using happ
  · have hcomp : ¬MDifferentiableAt (modelWithCornersSelf Real Real) I
        (fun r => alpha (c * r)) s := by
      intro hcurve
      let beta : Real → M := fun r => alpha (c * r)
      have hcurve' : MDifferentiableAt (modelWithCornersSelf Real Real) I beta
          (c⁻¹ * (c * s)) := by
        simpa only [beta, inv_mul_cancel_left₀ hc] using hcurve
      have hinv : MDifferentiableAt (modelWithCornersSelf Real Real)
          (modelWithCornersSelf Real Real) (fun r : Real => c⁻¹ * r) (c * s) := by
        exact mdifferentiableAt_iff_differentiableAt.mpr
          ((differentiableAt_const c⁻¹).mul differentiableAt_id)
      have hback := hcurve'.comp (c * s) hinv
      have heq : beta ∘ (fun r : Real => c⁻¹ * r) = alpha := by
        funext r
        simp only [beta, Function.comp_apply]
        field_simp [hc]
      rw [heq] at hback
      exact halpha hback
    simp only [mfderiv_zero_of_not_mdifferentiableAt hcomp,
      mfderiv_zero_of_not_mdifferentiableAt halpha]
    change (0 : E) = c • (0 : E)
    simp


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curve/VelocityScaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/RegularizedEquality.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem lCost_eq_lRegularizedCostC1
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x y : M)
    (tau : ℝ) (htau : 0 ≤ tau) :
    lCost S T x y tau = lRegularizedCostC1 S T 0 (Real.sqrt tau) x y := by
  unfold lCost lRegularizedCostC1
  simp_rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T _ tau htau]

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/RegularizedEquality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ParabolicScaling.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem lRegularizedLagrangian_parabolic
    (S : SolutionOn (I := I) (M := M) D)
    (t0 R T s : ℝ) (hR : 0 < R) (ht0 : t0 ∈ D.carrier)
    (alpha : ℝ → M) :
    lRegularizedLagrangian (parabolicSolution S t0 R hR ht0)
        (parabolicBackward t0 R T) (fun r => alpha ((Real.sqrt R)⁻¹ * r)) s =
      lRegularizedLagrangian S T alpha ((Real.sqrt R)⁻¹ * s) := by
  have hsqrt : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have htime : parabolicTime t0 R (parabolicBackward t0 R T - s ^ 2) =
      T - ((Real.sqrt R)⁻¹ * s) ^ 2 := by
    have hsq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR.le
    unfold parabolicTime parabolicBackward
    field_simp [hR.ne', hsqrt]
    nlinarith
  have hvelocity : lVelocity (I := I) (fun r => alpha ((Real.sqrt R)⁻¹ * r)) s =
      (Real.sqrt R)⁻¹ • lVelocity (I := I) alpha ((Real.sqrt R)⁻¹ * s) := by
    exact DifferentialGeometry.Geometry.mfderiv_comp_mul_apply_one
      alpha (Real.sqrt R)⁻¹ (inv_ne_zero hsqrt) s
  unfold lRegularizedLagrangian
  rw [parabolicSolution_scalar]
  change (1 / 2 : ℝ) *
      (scaleMetric R hR (S.base.metric
        (parabolicTime t0 R (parabolicBackward t0 R T - s ^ 2)))).inner _ _ _ +
      2 * s ^ 2 * (R⁻¹ * S.scalar
        (parabolicTime t0 R (parabolicBackward t0 R T - s ^ 2))
        (alpha ((Real.sqrt R)⁻¹ * s))) = _
  rw [htime, hvelocity]
  simp only [scaleMetric_inner, map_smul, smul_apply, smul_eq_mul]
  have hsq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR.le
  field_simp [hR.ne', hsqrt]
  rw [hsq]
  ring


theorem lRegularizedAction_parabolic
    (S : SolutionOn (I := I) (M := M) D)
    (t0 R T a b : ℝ) (hR : 0 < R) (ht0 : t0 ∈ D.carrier)
    (alpha : ℝ → M) :
    lRegularizedAction (parabolicSolution S t0 R hR ht0)
        (parabolicBackward t0 R T) (fun r => alpha ((Real.sqrt R)⁻¹ * r))
        (Real.sqrt R * a) (Real.sqrt R * b) =
      Real.sqrt R * lRegularizedAction S T alpha a b := by
  have hsqrt : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  unfold lRegularizedAction
  simp_rw [lRegularizedLagrangian_parabolic S t0 R T _ hR ht0 alpha]
  rw [intervalIntegral.integral_comp_mul_left _ (inv_ne_zero hsqrt)]
  simp only [inv_inv, inv_mul_cancel_left₀ hsqrt, smul_eq_mul]

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ParabolicScaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/ParabolicScaling.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem lRegularizedCostC1_parabolic
    (S : SolutionOn (I := I) (M := M) D)
    (t0 R T a b : ℝ) (hR : 0 < R) (ht0 : t0 ∈ D.carrier) (x y : M) :
    lRegularizedCostC1 (parabolicSolution S t0 R hR ht0) (parabolicBackward t0 R T)
        (Real.sqrt R * a) (Real.sqrt R * b) x y =
      Real.sqrt R * lRegularizedCostC1 S T a b x y := by
  have hsqrt : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  unfold lRegularizedCostC1
  conv_rhs => rw [← smul_eq_mul]
  rw [← Real.sInf_smul_of_nonneg (Real.sqrt_nonneg R)]
  congr 1
  ext z
  constructor
  · rintro ⟨beta, hbeta, hba, hbb, hbaction⟩
    let alpha : ℝ → M := fun r => beta (Real.sqrt R * r)
    have halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha :=
      hbeta.comp (contMDiff_const.mul contMDiff_id)
    refine Set.mem_smul_set.mpr ⟨lRegularizedAction S T alpha a b,
      ⟨alpha, halpha, hba, hbb, rfl⟩, ?_⟩
    have heq : (fun r => alpha ((Real.sqrt R)⁻¹ * r)) = beta := by
      funext r
      simp only [alpha, mul_inv_cancel_left₀ hsqrt]
    have hact := lRegularizedAction_parabolic S t0 R T a b hR ht0 alpha
    rw [heq] at hact
    exact hact.symm.trans hbaction
  · rintro ⟨w, ⟨alpha, halpha, ha, hb, haction⟩, hz⟩
    refine ⟨fun r => alpha ((Real.sqrt R)⁻¹ * r),
      halpha.comp (contMDiff_const.mul contMDiff_id), ?_, ?_, ?_⟩
    · simpa only [inv_mul_cancel_left₀ hsqrt] using ha
    · simpa only [inv_mul_cancel_left₀ hsqrt] using hb
    · rw [lRegularizedAction_parabolic S t0 R T a b hR ht0 alpha,
        haction]
      exact hz

theorem lCost_parabolic
    (S : SolutionOn (I := I) (M := M) D)
    (t0 R T tau : ℝ) (hR : 0 < R) (ht0 : t0 ∈ D.carrier)
    (htau : 0 ≤ tau) (x y : M) :
    lCost (parabolicSolution S t0 R hR ht0) (parabolicBackward t0 R T) x y (R * tau) =
      Real.sqrt R * lCost S T x y tau := by
  rw [lCost_eq_lRegularizedCostC1 _ _ _ _ _ (mul_nonneg hR.le htau),
    lCost_eq_lRegularizedCostC1 S T x y tau htau, Real.sqrt_mul hR.le]
  simpa only [mul_zero] using
    lRegularizedCostC1_parabolic S t0 R T 0 (Real.sqrt tau) hR ht0 x y

theorem redLength_parabolic
    (S : SolutionOn (I := I) (M := M) D)
    (t0 R T tau : ℝ) (hR : 0 < R) (ht0 : t0 ∈ D.carrier)
    (htau : 0 ≤ tau) (x y : M) :
    redLength (parabolicSolution S t0 R hR ht0) (parabolicBackward t0 R T) x y (R * tau) =
      redLength S T x y tau := by
  unfold redLength
  rw [lCost_parabolic S t0 R T tau hR ht0 htau x y, Real.sqrt_mul hR.le]
  have hsqrt : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  rw [show 2 * (Real.sqrt R * Real.sqrt tau) =
    Real.sqrt R * (2 * Real.sqrt tau) by ring]
  exact mul_div_mul_left _ _ hsqrt

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/ParabolicScaling.lean ======
