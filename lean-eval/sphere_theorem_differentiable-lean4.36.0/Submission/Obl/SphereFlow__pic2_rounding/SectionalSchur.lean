import Submission.Obl.SphereFlow__pic2_rounding.ManifoldSchur
import Submission.Obl.constant_curvature_sphere.AlgebraicCurvature

/-!
Recover Schur local constancy directly from the sectional Gram identity, with
no smoothness assumption on the scalar factor.
-/

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Pull back the accepted round curvature form through evaluation of fields. -/
noncomputable def schurFieldRound (x : M) :
    Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun Y :=
      { toFun Z :=
          (Submission.Obl.constant_curvature_sphere.roundCurvatureForm
            (X x) (Y x) (Z x)).comp (fieldEval x)
        map_add' := by intro Z W; ext V; simp [fieldEval]
        map_smul' := by intro c Z; ext V; simp [fieldEval] }
      map_add' := by intro Y Z; ext U V; simp [fieldEval]
      map_smul' := by intro c Y; ext U V; simp [fieldEval] }
  map_add' := by intro X Y; ext Z U V; simp [fieldEval]
  map_smul' := by intro c X; ext Z U V; simp [fieldEval]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem schurFieldRound_apply (x : M) (X Y Z W : Fields I M) :
    schurFieldRound (I := I) x X Y Z W =
      inner ℝ (Y x) (Z x) * inner ℝ (X x) (W x) -
        inner ℝ (X x) (Z x) * inner ℝ (Y x) (W x) := rfl

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

set_option maxSynthPendingDepth 4 in
/-- Polarization upgrades the sectional Gram identity to the full round
curvature identity, even before the scalar factor is known to be smooth. -/
theorem schur_round_of_sectional
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (κ : M → ℝ)
    (hsection : ∀ X Y : Fields I M, ∀ x,
      rm cov X Y Y X x = κ x *
        (inner ℝ (X x) (X x) * inner ℝ (Y x) (Y x) - (inner ℝ (X x) (Y x)) ^ 2))
    (X Y Z W : Fields I M) (x : M) :
    rm cov X Y Z W x = κ x *
      (inner ℝ (X x) (W x) * inner ℝ (Y x) (Z x) -
        inner ℝ (X x) (Z x) * inner ℝ (Y x) (W x)) := by
  have hzero : (curvatureForm cov x - κ x • schurFieldRound (I := I) x :
      Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ) = 0 := by
    apply Submission.Obl.constant_curvature_sphere.curvature_eq_zero_of_sectional_zero
    · intro A B C D
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        schurFieldRound_apply, curvatureForm_first cov x A B C D]
      ring
    · intro A B C D
      have h := congrArg (fun f : Scalars I M => f x) (rm_last cov htor hmet A B C D)
      simp only [rm_apply, ContMDiffMap.coe_neg, Pi.neg_apply] at h
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        schurFieldRound_apply, h]
      ring
    · intro A B C D
      have h := curvatureForm_cyclic cov htor x A B C D
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        schurFieldRound_apply]
      rw [real_inner_comm (A x) (C x), real_inner_comm (A x) (B x),
        real_inner_comm (B x) (C x)]
      linear_combination h
    · intro A B
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        schurFieldRound_apply]
      change rm cov A B B A x - _ = 0
      rw [hsection, real_inner_comm (B x) (A x)]
      ring
  have h := congrArg (fun R : Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ]
      Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ => R X Y Z W) hzero
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul, schurFieldRound_apply] at h
  change curvatureForm cov x X Y Z W = _
  nlinarith [h]

/-- The sectional Gram identity implies locally constant curvature in dimension
at least three, including on disconnected manifolds. -/
theorem schur_isLocallyConstant_of_sectional [I.Boundaryless]
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (κ : M → ℝ)
    (hsection : ∀ X Y : Fields I M, ∀ x,
      rm cov X Y Y X x = κ x *
        (inner ℝ (X x) (X x) * inner ℝ (Y x) (Y x) - (inner ℝ (X x) (Y x)) ^ 2)) :
    IsLocallyConstant κ := by
  let K : Scalars I M := ⟨κ, schur_factor_contMDiff cov (by omega) κ hsection⟩
  apply schur_isLocallyConstant cov hn htor hmet K
  intro X Y Z W
  ext x
  exact schur_round_of_sectional cov htor hmet κ hsection X Y Z W x

end Submission.Obl.SphereFlow__pic2_rounding
