import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorDerivative
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

open Bundle Function Finset
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

lemma rm_pointwise (htor : cov.torsion = 0) (U V W Z : Fields I M) (x : M) :
    Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.rm cov U V W Z x =
      Submission.Obl.constant_curvature_sphere.curvatureForm cov htor x (U x) (V x) (W x) (Z x) := by
  rw [Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.rm_apply,
    curvatureForm_apply, curvature_eq cov htor]
  exact (Submission.Obl.constant_curvature_sphere.curvatureForm_apply cov htor
    U.contMDiff V.contMDiff W.contMDiff x (Z x)).symm

/-- The curvature pairing is multilinear over smooth scalar functions. -/
noncomputable def curvatureTensor (htor : cov.torsion = 0) : SmoothTensor (I := I) (M := M) 4 :=
  MultilinearMap.mk'
    (fun X => Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.rm cov
      (X 0) (X 1) (X 2) (X 3)) (by
      intro X i U V
      ext x
      simp only [ContMDiffMap.coe_add, Pi.add_apply, rm_pointwise cov htor]
      fin_cases i <;> simp [Function.update, map_add, LinearMap.add_apply]) (by
      intro X i a U
      ext x
      change Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.rm cov
        (update X i (a • U) 0) (update X i (a • U) 1)
        (update X i (a • U) 2) (update X i (a • U) 3) x =
        a x * Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.rm cov
        (update X i U 0) (update X i U 1) (update X i U 2) (update X i U 3) x
      simp only [rm_pointwise cov htor]
      fin_cases i <;> simp [Function.update, smoothField_smul_apply, map_smul,
        LinearMap.smul_apply])

lemma curvatureTensor_apply (htor : cov.torsion = 0) (X : Fin 4 → Fields I M) (x : M) :
    curvatureTensor cov htor X x =
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 2) x) (X 3 x) := by
  change inner ℝ (curvature cov (X 0) (X 1) (X 2) x) (X 3 x) = _
  rw [curvature_eq cov htor]

/-- The algebraic unit-round tensor in the curvature convention used by `rm`. -/
noncomputable def unitRoundTensor : SmoothTensor (I := I) (M := M) 4 :=
  MultilinearMap.mk'
    (fun X => pairing (X 0) (X 3) * pairing (X 1) (X 2) -
      pairing (X 0) (X 2) * pairing (X 1) (X 3)) (by
      intro X i U V
      ext x
      fin_cases i <;> simp [Function.update, pairing_apply, inner_add_left, inner_add_right] <;> ring) (by
      intro X i a U
      ext x
      fin_cases i <;> simp [Function.update, pairing_apply, smoothField_smul_apply,
        inner_smul_left, inner_smul_right] <;> ring)

lemma unitRoundTensor_apply (X : Fin 4 → Fields I M) (x : M) :
    unitRoundTensor (I := I) X x =
      inner ℝ (X 0 x) (X 3 x) * inner ℝ (X 1 x) (X 2 x) -
      inner ℝ (X 0 x) (X 2 x) * inner ℝ (X 1 x) (X 3 x) := rfl

lemma scalarDirection_pairing
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (U V W : Fields I M) :
    scalarDirection U (pairing V W) =
      pairing (fieldConnection cov U V) W + pairing V (fieldConnection cov U W) :=
  direction_pairing cov hmet U V W

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
