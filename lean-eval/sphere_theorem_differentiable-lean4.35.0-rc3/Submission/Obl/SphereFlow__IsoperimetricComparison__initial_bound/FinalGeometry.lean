import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ShortBoundary

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The short-boundary theorem with the explicit metric data of the frozen
statement. The metric instances are confined to this proof. -/
theorem shortBoundaryEstimate_explicit
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @IsMetricCompatible E _ _ H _ I M _ _ _ (RiemannianBundle.mk g) cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hk : 0 < k)
    (hP : ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
        g.inner x (X x) (Y x) = 0 →
        (mvfderiv I (fun y => mvfderiv I v y (X y)) x (X x) -
          mvfderiv I v x (cov X x (X x))) +
        (mvfderiv I (fun y => mvfderiv I v y (Y y)) x (Y x) -
          mvfderiv I v x (cov Y x (Y x))) = g.inner x (curv cov X Y Y x) (X x) - k) :
    ShortBoundaryEstimate g k := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg.continuous, fun _ _ _ => rfl⟩
  letI : ContMDiffCovariantDerivative cov ∞ := hcov
  exact shortBoundaryEstimate_of_poisson cov hg hdim htor hmet hv hk hP

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
