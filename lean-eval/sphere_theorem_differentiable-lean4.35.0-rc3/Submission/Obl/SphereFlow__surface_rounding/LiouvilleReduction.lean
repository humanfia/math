import Submission.Obl.SphereFlow__surface_rounding.ScalarConstruction

/-!
# Reduction of surface rounding to scalar solution existence

The only hypothesis added here is the existence of a smooth conformal factor
solving the Liouville equation with positive locally constant target curvature.
All geometric output in the frozen surface-rounding conclusion then follows
from the checked conformal construction.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The analytic existence statement needed to round a surface conformally.
This definition does not assert existence of a solution. -/
def HasLiouvilleSolution
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∃ u κ : M → ℝ,
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u ∧
    IsLocallyConstant κ ∧ (∀ x, 0 < κ x) ∧
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
        g.inner x (X x) (Y x) = 0 →
        (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) -
          mvfderiv I u x (cov X x (X x))) +
        (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) -
          mvfderiv I u x (cov Y x (Y x))) =
        g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
          κ x * Real.exp (2 * u x)

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- A scalar solution supplies exactly the geometric conclusion of o015. -/
theorem rounding_of_liouville_solution
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (hsol : HasLiouvilleSolution g cov) :
    ∃ (g' : RiemannianMetric (TangentSpace I : M → Type _))
      (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ),
      (∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g'.inner x (X x) (Y x))) ∧
      cov'.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g') cov' ∧
      IsLocallyConstant κ ∧ (∀ x, 0 < κ x) ∧
      (∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x, g'.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) =
          κ x * (g'.inner x (X x) (X x) * g'.inner x (Y x) (Y x) -
            g'.inner x (X x) (Y x) ^ 2)) := by
  obtain ⟨u, κ, hu, hκ, hκpos, hsol⟩ := hsol
  obtain ⟨g', cov', hg', hc', htor', hmet', hcurv⟩ :=
    conformal_metric_of_scalar_equation g hdim hg cov hc htor hmet u κ hu hsol
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g'.inner, hg', fun _ _ _ => rfl⟩
  refine ⟨g', cov', κ, ?_, htor', hmet', hκ, hκpos, hcurv⟩
  intro X Y hX hY
  change ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => inner ℝ (X x) (Y x))
  exact ContMDiff.inner_bundle (E := TangentSpace I) hX hY

end Submission.Obl.SphereFlow__surface_rounding
