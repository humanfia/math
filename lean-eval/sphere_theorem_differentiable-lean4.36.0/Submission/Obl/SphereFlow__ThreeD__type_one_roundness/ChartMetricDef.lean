import Mathlib

/-!
# The coordinate expression of a Riemannian metric in an extended chart

For a metric `g` on `M`, a point `p` and `u` in the target of the extended chart at `p`,
`chartMetric g p u v w = g (D v) (D w)` where `D` is the derivative of the inverse chart at `u`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ChartMetric

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of the inverse extended chart at `p`, at the chart point `u`. -/
noncomputable def chartDeriv (p : M) (u : E) : E →L[ℝ] E :=
  mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) u

/-- The metric at a point, as a bilinear form on the model space. -/
noncomputable def innerAt (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  g.inner x

theorem innerAt_apply (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (v w : E) :
    innerAt g x v w = g.inner x v w :=
  rfl

/-- The metric `g` in the extended chart at `p`. -/
noncomputable def chartMetric (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : M)
    (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerAt g ((extChartAt I p).symm u)).bilinearComp
    (chartDeriv (I := I) p u) (chartDeriv (I := I) p u)

theorem chartMetric_apply (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : M)
    (u v w : E) :
    chartMetric g p u v w =
      g.inner ((extChartAt I p).symm u) (chartDeriv (I := I) p u v) (chartDeriv (I := I) p u w) :=
  rfl

theorem chartMetric_symm (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : M)
    (u v w : E) : chartMetric g p u v w = chartMetric g p u w v := by
  simp only [chartMetric_apply]
  exact g.symm _ _ _

theorem chartMetric_nonneg (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : M)
    (u v : E) : 0 ≤ chartMetric g p u v v := by
  rw [chartMetric_apply]
  by_cases h : chartDeriv (I := I) p u v = 0
  · rw [h, ← innerAt_apply, map_zero]
  · exact (g.pos _ _ h).le

theorem chartMetric_pos [IsManifold I 1 M] (g : RiemannianMetric (TangentSpace I : M → Type _))
    (p : M) {u : E} (hu : u ∈ (extChartAt I p).target) {v : E} (hv : v ≠ 0) :
    0 < chartMetric g p u v v := by
  rw [chartMetric_apply]
  apply g.pos
  intro h0
  obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hu
  apply hv
  have h1 : e v = 0 := by
    have h2 : (e : TangentSpace 𝓘(ℝ, E) u →L[ℝ] TangentSpace I ((extChartAt I p).symm u)) v
        = chartDeriv (I := I) p u v := by
      rw [he]; rfl
    rw [← h2] at h0
    exact h0
  exact (e.map_eq_zero_iff).mp h1

end ChartMetric

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
