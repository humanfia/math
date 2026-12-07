import Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling.Tensors
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (A : CovariantDerivative I E (TangentSpace I : M → Type _))
  [A.ContMDiffCovariantDerivative ∞] (htor : A.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible A)

include hmet in
lemma curvatureForm_symmetries (x : M) :
    (∀ a b c d, curvatureForm A htor x a b c d = -curvatureForm A htor x b a c d) ∧
    (∀ a b c d, curvatureForm A htor x a b c d = -curvatureForm A htor x a b d c) ∧
    (∀ a b c d, curvatureForm A htor x a b c d + curvatureForm A htor x b c a d +
      curvatureForm A htor x c a b d = 0) := by
  let L := linearSmoothExtension (I := I) x
  have hL (v : TangentSpace I x) := contMDiff_linearSmoothExtension (I := I) x v
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    change inner ℝ (LeanEval.Geometry.SphereTheorem.curv A (L a) (L b) (L c) x) d =
      -inner ℝ (LeanEval.Geometry.SphereTheorem.curv A (L b) (L a) (L c) x) d
    rw [curv_swap, inner_neg_left]
  · intro a b c d
    change inner ℝ (LeanEval.Geometry.SphereTheorem.curv A (L a) (L b) (L c) x) d =
      -inner ℝ (LeanEval.Geometry.SphereTheorem.curv A (L a) (L b) (L d) x) c
    simpa only [L, linearSmoothExtension_self] using
      inner_curv_skew_last A hmet htor (hL a) (hL b) (hL c) (hL d) x
  · intro a b c d
    change inner ℝ (LeanEval.Geometry.SphereTheorem.curv A (L a) (L b) (L c) x) d +
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv A (L b) (L c) (L a) x) d +
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv A (L c) (L a) (L b) x) d = 0
    have h := congrArg (fun v : TangentSpace I x => inner ℝ v d)
      (curv_first_bianchi A htor (hL a) (hL b) (hL c) x)
    simpa only [inner_add_left, inner_zero_left] using h

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma curvatureForm_sectional_bound
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
      inner ℝ (X x) (Y x) = 0 →
      |inner ℝ (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)| ≤ 1)
    (x : M) (u v : TangentSpace I x) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    |curvatureForm A htor x u v v u| ≤ 1 := by
  let L := linearSmoothExtension (I := I) x
  have hL (w : TangentSpace I x) := contMDiff_linearSmoothExtension (I := I) x w
  have heL (w : TangentSpace I x) : L w x = w := linearSmoothExtension_self x w
  have h := hsec (L u) (L v) (hL u) (hL v) x
  simp only [heL] at h
  exact h hu hv huv

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- Multiplying an orthonormal frame by `sqrt b` gives a frame for the original
metric, and multiplies its covariant curvature coefficients by `b`. -/
lemma rescaled_frame {n : ℕ} (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x))
    (g0 : RiemannianMetric (TangentSpace I : M → Type _)) (b : ℝ) (hb : 0 < b)
    (hscale : ∀ y (v w : TangentSpace I y), inner ℝ v w = b * g0.inner y v w) :
    ∃ X : Fin n → (y : M) → TangentSpace I y,
      (∀ i, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X i y))) ∧
      (∀ i j, g0.inner x (X i x) (X j x) = if i = j then 1 else 0) ∧
      (fun i j k l => g0.inner x
        (LeanEval.Geometry.SphereTheorem.curv A (X i) (X j) (X l) x) (X k x)) =
        b • tensorOf (curvatureForm A htor x) e := by
  classical
  let X : Fin n → (y : M) → TangentSpace I y :=
    fun i => Real.sqrt b • linearSmoothExtension (I := I) x (e i)
  have hX (i : Fin n) : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X i y)) :=
    contMDiff_const.smul_section (contMDiff_linearSmoothExtension x (e i))
  have hval (i : Fin n) : X i x = Real.sqrt b • e i := by
    simp only [X, Pi.smul_apply, linearSmoothExtension_self]
  refine ⟨X, hX, ?_, ?_⟩
  · intro i j
    apply mul_left_cancel₀ hb.ne'
    rw [← hscale x, hval, hval, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, Real.mul_self_sqrt hb.le, e.inner_eq_ite]
  · funext i j k l
    change g0.inner x (LeanEval.Geometry.SphereTheorem.curv A (X i) (X j) (X l) x)
      (X k x) = b * tensorOf (curvatureForm A htor x) e i j k l
    apply mul_left_cancel₀ hb.ne'
    rw [← hscale x,
      ← curvatureForm_apply A htor (hX i) (hX j) (hX l) x (X k x)]
    simp only [hval, map_smul, LinearMap.smul_apply, smul_eq_mul, tensorOf]
    calc
      _ = (Real.sqrt b ^ 2)^2 * curvatureForm A htor x (e i) (e j) (e l) (e k) := by ring
      _ = _ := by rw [Real.sq_sqrt hb.le]; ring

end Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling
