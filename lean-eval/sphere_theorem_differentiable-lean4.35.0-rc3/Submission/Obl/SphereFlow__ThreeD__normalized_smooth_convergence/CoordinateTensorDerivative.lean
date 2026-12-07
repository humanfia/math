import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateConnectionGeometry
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BilinearTensorGeometry

/-! Coordinate realization of intrinsic covariant derivatives. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

/-- The intrinsic derivative of a bilinear tensor has the usual coordinate formula. -/
lemma bilinearCovariantDerivative_chart {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      ∞ (fun y => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g.inner y)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g) cov)
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (x q : M) (hq : q ∈ (chartAt H x).source)
    (hB : BilinearMDifferentiableAt (I := I) B q)
    (hBc : ContDiffAt ℝ ∞ (chartBilinear (I := I) B x) (extChartAt I x q))
    (i j k : Fin n) :
    bilinearCovariantDerivative B cov q (frameMap I x q (b i))
      (frameMap I x q (b j)) (frameMap I x q (b k)) =
      fderiv ℝ (fun z => chartBilinear (I := I) B x z (b j) (b k)) (extChartAt I x q) (b i) -
        ∑ a, chartChristoffel b g x a i j (extChartAt I x q) *
          chartBilinear (I := I) B x (extChartAt I x q) (b a) (b k) -
        ∑ a, chartChristoffel b g x a i k (extChartAt I x q) *
          chartBilinear (I := I) B x (extChartAt I x q) (b j) (b a) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have hY := (crl_contMDiffAt_frame (I := I) hq (b j)).mdifferentiableAt (by simp)
  have hZ := (crl_contMDiffAt_frame (I := I) hq (b k)).mdifferentiableAt (by simp)
  rw [bilinearCovariantDerivative_apply B cov q hB _
    (fun y => frameMap I x y (b j)) (fun y => frameMap I x y (b k)) hY hZ]
  unfold bilinearCovariantExpression
  have hf : DifferentiableAt ℝ (fun z => chartBilinear (I := I) B x z (b j) (b k))
      (extChartAt I x q) :=
    ((hBc.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have he : (fun y => B y (frameMap I x y (b j)) (frameMap I x y (b k))) =ᶠ[𝓝 q]
      (fun z => chartBilinear (I := I) B x z (b j) (b k)) ∘ extChartAt I x := by
    filter_upwards [(chartAt H x).open_source.mem_nhds hq] with y hy
    dsimp only [Function.comp_apply]
    rw [chartBilinear_apply, (extChartAt I x).left_inv (by simpa using hy)]
  rw [crl_mvfderiv_frame (I := I) hq hf he,
    cov_frame_eq_sum b g hg cov htor hmet x q hq i j,
    cov_frame_eq_sum b g hg cov htor hmet x q hq i k]
  have hval (u v : E) : chartBilinear (I := I) B x (extChartAt I x q) u v =
      B q (frameMap I x q u) (frameMap I x q v) := by
    rw [chartBilinear_apply, (extChartAt I x).left_inv (by simpa using hq)]
  simp only [hval, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
