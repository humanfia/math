import Submission.Obl.SphereFlow__pic2_rounding.SectionalBounds
import Submission.Obl.SphereFlow__pic2_rounding.SectionalSchur
import Submission.Obl.SphereFlow__pic2_rounding.TensorSchur
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

/-! From sectional pinching to a full curvature-tensor defect bound. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

set_option maxSynthPendingDepth 4

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hfirst : ∀ u v w z, R u v w z = -R v u w z)
  (hlast : ∀ u v w z, R u v w z = -R u v z w)
  (hcyc : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0)

include hfirst hlast hcyc in
/-- Polarization applies equally to a defect from constant curvature. -/
theorem curvature_defect_bound_of_sectional {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ)
    (hsec : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → |R u v v u - q| ≤ ε)
    (u v w z : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    |R u v w z - q * (inner ℝ u z * inner ℝ v w - inner ℝ u w * inner ℝ v z)| ≤ 6 * ε := by
  let D := R - q • Submission.Obl.constant_curvature_sphere.roundCurvatureForm (V := V)
  have hD (a b c d : V) : D a b c d =
      R a b c d - q * (inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d) := rfl
  have hf : ∀ a b c d, D a b c d = -D b a c d := by
    intro a b c d
    simp only [hD, hfirst a b c d]
    ring
  have hl : ∀ a b c d, D a b c d = -D a b d c := by
    intro a b c d
    simp only [hD, hlast a b c d]
    ring
  have hc : ∀ a b c d, D a b c d + D b c a d + D c a b d = 0 := by
    intro a b c d
    simp only [hD]
    rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]
    linear_combination hcyc a b c d
  have hs : ∀ a b : V, ‖a‖ = 1 → ‖b‖ = 1 → inner ℝ a b = 0 → |D a b b a| ≤ ε := by
    intro a b ha hb hab
    rw [hD, real_inner_comm a b, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ha, hb, hab]
    simpa using hsec a b ha hb hab
  have h := curvature_bound_of_sectional_bound D hf hl hc hε hs u v w z hu hv hw hz
  simpa only [hD, mul_comm (inner ℝ v w) (inner ℝ u z)] using h

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- The sectional defect estimate for smooth test fields implies the tensor
defect estimate on arbitrary unit test fields. -/
theorem rm_defect_bound_of_sectional
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ)
    (hsec : ∀ U V : Fields I M, ‖U x‖ = 1 → ‖V x‖ = 1 → inner ℝ (U x) (V x) = 0 →
      |rm cov U V V U x - q| ≤ ε)
    (X : Fin 4 → Fields I M) (hX : ∀ i, ‖X i x‖ = 1) :
    |rm cov (X 0) (X 1) (X 3) (X 2) x - q * roundEvaluation X x| ≤ 6 * ε := by
  let L (v : TangentSpace I x) : Fields I M :=
    ⟨Submission.Obl.constant_curvature_sphere.linearSmoothExtension x v,
      Submission.Obl.constant_curvature_sphere.contMDiff_linearSmoothExtension x v⟩
  have hL (v : TangentSpace I x) : L v x = v :=
    Submission.Obl.constant_curvature_sphere.linearSmoothExtension_self x v
  let C := Submission.Obl.constant_curvature_sphere.curvatureForm cov htor x
  have hC (u v w z : TangentSpace I x) : C u v w z = rm cov (L u) (L v) (L w) (L z) x := by
    rw [rm_apply, curvatureForm_apply, curvature_eq cov htor]
    change inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov
      (L u) (L v) (L w) x) z = inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov
      (L u) (L v) (L w) x) (L z x)
    rw [hL]
  have hf : ∀ u v w z, C u v w z = -C v u w z := by
    intro u v w z
    simp only [hC]
    exact congrArg (fun f : Scalars I M => f x) (rm_first cov (L u) (L v) (L w) (L z))
  have hl : ∀ u v w z, C u v w z = -C u v z w := by
    intro u v w z
    simp only [hC]
    exact congrArg (fun f : Scalars I M => f x) (rm_last cov htor hmet (L u) (L v) (L w) (L z))
  have hc : ∀ u v w z, C u v w z + C v w u z + C w u v z = 0 := by
    intro u v w z
    simp only [hC]
    exact curvatureForm_cyclic cov htor x (L u) (L v) (L w) (L z)
  have hs : ∀ u v : TangentSpace I x, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 →
      |C u v v u - q| ≤ ε := by
    intro u v hu hv huv
    rw [hC]
    apply hsec <;> simpa only [hL]
  have h := curvature_defect_bound_of_sectional C hf hl hc hε q hs
    (X 0 x) (X 1 x) (X 3 x) (X 2 x) (hX 0) (hX 1) (hX 3) (hX 2)
  have hv : C (X 0 x) (X 1 x) (X 3 x) (X 2 x) =
      rm cov (X 0) (X 1) (X 3) (X 2) x := by
    rw [rm_apply, curvatureForm_apply, curvature_eq cov htor]
    exact Submission.Obl.constant_curvature_sphere.curvatureForm_apply cov htor
      (X 0).contMDiff (X 1).contMDiff (X 3).contMDiff x (X 2 x)
  rw [hv] at h
  exact h

end Submission.Obl.SphereFlow__pic2_rounding
