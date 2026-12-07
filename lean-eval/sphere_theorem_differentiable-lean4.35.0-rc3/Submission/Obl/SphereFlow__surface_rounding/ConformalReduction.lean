import Submission.Obl.SphereFlow__surface_rounding.ConformalCurvature
import Submission.Obl.SphereFlow__surface_rounding.MetricGaussian
import Submission.Obl.SphereFlow__surface_rounding.Gradient

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__normalize_curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- To obtain the full curvature identity for `q g`, it suffices to calculate its
connection on pairs orthonormal for `g`. This avoids choosing global frames or
normalizing vector fields by a varying factor. -/
theorem rescaleMetric_curvature_identity
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (q : M → ℝ) (hq : ∀ x, 0 < q x)
    (hgq : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((rescaleMetric g q hq).inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (rescaleMetric g q hq)) cov)
    (κ : M → ℝ)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
        g.inner x (X x) (Y x) = 0 →
        g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = κ x * q x) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, (rescaleMetric g q hq).inner x
          (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
        κ x * ((rescaleMetric g q hq).inner x (X x) (X x) *
          (rescaleMetric g q hq).inner x (Y x) (Y x) -
          (rescaleMetric g q hq).inner x (X x) (Y x) ^ 2) := by
  obtain ⟨K, hKs, hK⟩ := exists_smooth_gaussianCurvature
    (rescaleMetric g q hq) hdim hgq cov hc htor hmet
  have heq : K = κ := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    funext x
    obtain ⟨U, V, hUU, hVV, hUV⟩ := exists_orthonormal_fields (I := I) hdim x
    have hUU' : g.inner x (U x) (U x) = 1 := hUU
    have hVV' : g.inner x (V x) (V x) = 1 := hVV
    have hUV' : g.inner x (U x) (V x) = 0 := hUV
    have h := hK U V U.contMDiff V.contMDiff x
    have h' := hsec U V U.contMDiff V.contMDiff x hUU' hVV' hUV'
    simp only [rescaleMetric_inner, h', hUU', hVV', hUV', mul_one, mul_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    apply (mul_right_cancel₀ (mul_ne_zero (ne_of_gt (hq x)) (ne_of_gt (hq x))))
    calc
      K x * (q x * q x) = q x * (κ x * q x) := h.symm
      _ = κ x * (q x * q x) := by ring
  exact heq ▸ hK

end Submission.Obl.SphereFlow__surface_rounding
