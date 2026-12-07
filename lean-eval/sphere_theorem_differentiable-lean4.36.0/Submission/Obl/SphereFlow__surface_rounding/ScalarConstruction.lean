import Submission.Obl.SphereFlow__surface_rounding.ConformalReduction
import Submission.Obl.SphereFlow__surface_rounding.Trace

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__normalize_curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- A solution of the scalar conformal-curvature equation constructs a smooth
metric and connection with the prescribed full sectional numerator. -/
theorem conformal_metric_of_scalar_equation
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (u κ : M → ℝ) (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    (hsol : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
        g.inner x (X x) (Y x) = 0 →
        (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) -
          mvfderiv I u x (cov X x (X x))) +
        (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) -
          mvfderiv I u x (cov Y x (Y x))) =
        g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
          κ x * Real.exp (2 * u x)) :
    ∃ (g' : RiemannianMetric (TangentSpace I : M → Type _))
      (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)),
      ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g'.inner x)) ∧
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ∧
      cov'.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g') cov' ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x, g'.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) =
          κ x * (g'.inner x (X x) (X x) * g'.inner x (Y x) (Y x) -
            g'.inner x (X x) (Y x) ^ 2) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  let A : Fields I M := ⟨gradient (I := I) u, contMDiff_gradient hu⟩
  have hA (x : M) (v : TangentSpace I x) : g.inner x (A x) v = mvfderiv I u x v :=
    gradient_inner u x v
  let q : M → ℝ := fun x => Real.exp (2 * u x)
  have hq (x : M) : 0 < q x := Real.exp_pos _
  have hqs : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ q := contMDiff_exp_two_mul hu
  let gq := rescaleMetric g q hq
  let covq := metricConformalConnection cov A
  have hpair := smooth_metric_pairings g hg
  have hpairq := smooth_pairing_rescaleMetric g hpair q hq hqs
  have hgq := Submission.SphereFlow.metric_regularity gq hpairq
  have htorq : covq.torsion = 0 := torsion_conformalConnection
    g cov (fun x => g.inner x (A x)) A htor
  have hqd (x : M) (v : TangentSpace I x) :
      mvfderiv I q x v = 2 * q x * g.inner x (A x) v := by
    rw [hA]
    exact mvfderiv_exp_two_mul hu x v
  have hmetq : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk gq) covq :=
    compatible_conformalConnection g hpair cov hmet (fun x => g.inner x (A x)) A
      (fun _ _ => rfl) q hq hqs hqd
  have hcq := Submission.SphereFlow.connection_regularity gq hgq covq htorq hmetq
  refine ⟨gq, covq, hgq, hcq, htorq, hmetq, ?_⟩
  apply rescaleMetric_curvature_identity g hdim q hq hgq covq hcq htorq hmetq κ
  intro X Y hX hY x hXX hYY hXY
  let XB : Fields I M := ⟨X, hX⟩
  let YB : Fields I M := ⟨Y, hY⟩
  have hess (Z : Fields I M) :
      inner ℝ (nabla cov Z A x) (Z x) =
        mvfderiv I (fun y => mvfderiv I u y (Z y)) x (Z x) -
          mvfderiv I u x (cov Z x (Z x)) :=
    gradient_cov_inner cov hmet hu Z Z.contMDiff x

  have hr := metricConformalConnection_sectional cov htor hmet A XB YB x hXX hYY hXY
  rw [curvatureForm_apply, curvature_eq cov htor, hess XB, hess YB] at hr
  have hn := inner_sq_add_inner_sq_of_finrank_two hdim (X x) (Y x) (A x) hXX hYY hXY
  change g.inner x (A x) (X x) ^ 2 + g.inner x (A x) (Y x) ^ 2 =
    g.inner x (A x) (A x) at hn
  have hs := hsol X Y hX hY x hXX hYY hXY
  change g.inner x (LeanEval.Geometry.SphereTheorem.curv covq X Y Y x) (X x) =
    κ x * Real.exp (2 * u x)
  change g.inner x (LeanEval.Geometry.SphereTheorem.curv covq X Y Y x) (X x) =
    g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) -
        mvfderiv I u x (cov X x (X x))) -
      (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) -
        mvfderiv I u x (cov Y x (Y x))) + g.inner x (A x) (X x) ^ 2 +
      g.inner x (A x) (Y x) ^ 2 - g.inner x (A x) (A x) at hr
  linarith

/-- A scalar solution with constant right-hand curvature supplies all data in
the conformal-surface-rounding obligation. No positivity of `k` is needed. -/
theorem conformal_surface_rounding
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (u : M → ℝ) (k : ℝ) (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    (hsol : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
        g.inner x (X x) (Y x) = 0 →
        (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) -
          mvfderiv I u x (cov X x (X x))) +
        (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) -
          mvfderiv I u x (cov Y x (Y x))) =
        g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
          k * Real.exp (2 * u x)) :
    ∃ (g' : RiemannianMetric (TangentSpace I : M → Type _))
      (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)),
      ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g'.inner x)) ∧
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ∧
      cov'.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g') cov' ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x, g'.inner x (X x) (X x) = 1 → g'.inner x (Y x) (Y x) = 1 →
          g'.inner x (X x) (Y x) = 0 →
          g'.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = k := by
  obtain ⟨g', cov', hg', hc', htor', hmet', hcurv⟩ :=
    conformal_metric_of_scalar_equation g hdim hg cov hc htor hmet u (fun _ => k) hu hsol
  refine ⟨g', cov', hg', hc', htor', hmet', ?_⟩
  intro X Y hX hY x hXX hYY hXY
  rw [hcurv X Y hX hY x, hXX, hYY, hXY]
  ring

end Submission.Obl.SphereFlow__surface_rounding
