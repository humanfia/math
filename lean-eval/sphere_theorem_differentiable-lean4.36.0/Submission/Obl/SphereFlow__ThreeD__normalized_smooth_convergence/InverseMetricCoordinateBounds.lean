import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCoordinateJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.InverseMetricBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciGradientGeometry

/-! Uniform inverse-metric coefficient bounds in fixed charts. -/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

variable (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
    (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
    (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))


lemma chartMetricForm_pos (x : M) {z : E} (hz : z ∈ (extChartAt I x).target)
    (t : ℝ) (v : E) (hv : v ≠ 0) : 0 < chartMetricForm (g t) x z v v := by
  have hq : (extChartAt I x).symm z ∈ (chartAt H x).source := mem_source_of_mem_target hz
  apply (g t).pos _
  rw [← frameEquiv_apply (I := I) x _ hq]
  simpa only [map_zero] using (frameEquiv (I := I) x _ hq).injective.ne hv

include hsm in
lemma inverse_chart_metric_power_bound {n : ℕ} (hn : Module.finrank ℝ E = n) (hn0 : 0 < n)
    (b : Module.Basis (Fin n) ℝ E) (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ)
    (hlower : ∀ t ∈ Ico 0 T, ∀ y (v : TangentSpace I y),
      κ*(g 0).inner y v v ≤ (4*(T-t))⁻¹ * (g t).inner y v v)
    (x : M) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (extChartAt I x).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ i j,
      |invMat (gco b g x) i j (t,z)| ≤ C*(T-t)⁻¹ := by
  classical
  have hP (i : Fin n) : ContinuousOn (fun z => invMat (gco b g x) i i (0,z)) K := by
    have hc := (invMat_contDiffOn (gco_contDiffOn_T b T g hsm x) (det_ne_zero_domT b T g x) i i).continuousOn
    have hm : ContinuousOn (fun z : E => ((0:ℝ),z)) K := continuousOn_const.prodMk continuousOn_id
    exact hc.comp hm (fun z hz => ⟨⟨le_rfl,hT⟩,hKU hz⟩)
  have hc : ContinuousOn (fun z (i : Fin n) => invMat (gco b g x) i i (0,z)) K :=
    continuousOn_pi.mpr hP
  obtain ⟨D₀,hD₀⟩ := hK.exists_bound_of_continuousOn hc
  let D := |D₀|+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hdiag (z : E) (hz : z ∈ K) (i : Fin n) : invMat (gco b g x) i i (0,z) ≤ D := by
    calc
      _ ≤ |invMat (gco b g x) i i (0,z)| := le_abs_self _
      _ ≤ ‖fun j : Fin n => invMat (gco b g x) j j (0,z)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_le_pi_norm (fun j : Fin n => invMat (gco b g x) j j (0,z)) i
      _ ≤ D₀ := hD₀ z hz
      _ ≤ D := by dsimp [D]; linarith [le_abs_self D₀]
  refine ⟨(n:ℝ)*D/(4*κ), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht z hz i j
  have hr : 0 < T-t := sub_pos.mpr ht.2
  have hcomp (v : E) : (4*κ*(T-t))*chartMetricForm (g 0) x z v v ≤
      chartMetricForm (g t) x z v v := by
    have hh := hlower t ⟨ht.1.le,ht.2⟩ ((extChartAt I x).symm z)
      (frameMap I x ((extChartAt I x).symm z) v)
    change κ*chartMetricForm (g 0) x z v v ≤
      (4*(T-t))⁻¹*chartMetricForm (g t) x z v v at hh
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(T-t))
    rw [mul_inv_cancel_left₀ (by positivity : 4*(T-t) ≠ 0)] at hm
    nlinarith only [hm]
  have hh := inverse_gram_entries_le_of_comparison hn hn0 b
    (bil (chartMetricForm (g t) x z)) (bil (chartMetricForm (g 0) x z))
    (fun v w => (g t).symm _ _ _) (fun v hv => chartMetricForm_pos g x (hKU hz) t v hv)
    (fun v w => (g 0).symm _ _ _) (fun v hv => chartMetricForm_pos g x (hKU hz) 0 v hv)
    (by positivity : 0 < 4*κ*(T-t)) hD hcomp (hdiag z hz) i j
  change |invMat (gco b g x) i j (t,z)| ≤ (n:ℝ)*D/(4*κ*(T-t)) at hh
  convert hh using 1 <;> field_simp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
