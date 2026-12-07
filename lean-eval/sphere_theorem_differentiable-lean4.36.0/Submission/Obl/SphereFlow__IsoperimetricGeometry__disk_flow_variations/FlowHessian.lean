import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ConformalCurvature

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

lemma normalized_flow_hessian_eq {d k u h c : ℝ}
    (heq : d = k + Real.exp (-2 * u) * (h - c)) :
    h = c - (k - d) * Real.exp (2 * u) := by
  have hexp : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero]
  have hm := congrArg (fun a => (a - k) * Real.exp (2 * u)) heq
  have hm' : (d - k) * Real.exp (2 * u) = h - c := by
    calc
      _ = (k + Real.exp (-2 * u) * (h - c) - k) * Real.exp (2 * u) := hm
      _ = (Real.exp (-2 * u) * Real.exp (2 * u)) * (h - c) := by ring
      _ = h - c := by rw [hexp, one_mul]
  linarith only [hm']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- At a flow time, its frame equation gives the prescribed conformal curvature
`k - d_t w`, with no choice of an orthonormal frame in the result. -/
theorem flow_frame_hessian {w : ℝ → M → ℝ} {t k : ℝ}
    (hw : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 → HasDerivAt (fun r => w r x)
          (k + Real.exp (-2 * w t x) *
            (((mvfderiv I (fun y => mvfderiv I (w t) y (X y)) x (X x) -
              mvfderiv I (w t) x (cov X x (X x))) +
              (mvfderiv I (fun y => mvfderiv I (w t) y (Y y)) x (Y x) -
              mvfderiv I (w t) x (cov Y x (Y x)))) - inner ℝ (curv cov X Y Y x) (X x))) t)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) (x : M)
    (hXX : inner ℝ (X x) (X x) = 1) (hYY : inner ℝ (Y x) (Y x) = 1)
    (hXY : inner ℝ (X x) (Y x) = 0) :
    (mvfderiv I (fun y => mvfderiv I (w t) y (X y)) x (X x) -
      mvfderiv I (w t) x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I (w t) y (Y y)) x (Y x) -
      mvfderiv I (w t) x (cov Y x (Y x))) =
        inner ℝ (curv cov X Y Y x) (X x) -
          (k - deriv (fun r => w r x) t) * Real.exp (2 * w t x) :=
  normalized_flow_hessian_eq (hw X Y hX hY x hXX hYY hXY).deriv

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
