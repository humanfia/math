import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateJetCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetReduction
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Smooth

/-!
# From metric coefficients to the frozen test-field chart jets

A coordinate metric is a continuous bilinear form on the fixed model space.
Bounds on its jets give the exact test-field pairing bounds required by the
convergence reduction, after restricting to a compact ball in the chart.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]

/-- The metric pulled back to the fixed coordinate frame, as a bilinear map. -/
noncomputable def chartMetricForm
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (g.inner ((extChartAt I x).symm z)
        (frameMap I x ((extChartAt I x).symm z) u)).comp
          (frameMap I x ((extChartAt I x).symm z))
      map_add' := by
        intro u v
        ext w
        change g.inner _ (frameMap I x _ (u + v)) (frameMap I x _ w) =
          g.inner _ (frameMap I x _ u) (frameMap I x _ w) +
          g.inner _ (frameMap I x _ v) (frameMap I x _ w)
        rw [map_add, map_add, add_apply]
      map_smul' := by
        intro a u
        ext w
        change g.inner _ (frameMap I x _ (a • u)) (frameMap I x _ w) =
          a • g.inner _ (frameMap I x _ u) (frameMap I x _ w)
        simp only [map_smul, smul_apply, RingHom.id_apply] }

/-- The coordinates of a vector field in the fixed tangent trivialization. -/
noncomputable def chartVector (X : (y : M) → TangentSpace I y) (x : M) (z : E) : E :=
  ((trivializationAt E (TangentSpace I : M → Type _) x)
    ⟨(extChartAt I x).symm z, X ((extChartAt I x).symm z)⟩).2

lemma chartVector_contDiffOn (X : (y : M) → TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => Bundle.TotalSpace.mk' E y (X y))) (x : M) :
    ContDiffOn ℝ ∞ (chartVector X x) (extChartAt I x).target := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hcoords : ContMDiffOn I (modelWithCornersSelf ℝ E) ∞
      (fun y => (e ⟨y, X y⟩).2) e.baseSet := by
    intro y hy
    exact (e.contMDiffWithinAt_section e.baseSet hy).mp (hX y).contMDiffWithinAt
  apply contMDiffOn_iff_contDiffOn.mp
  apply hcoords.comp (contMDiffOn_extChartAt_symm x)
  intro z hz
  have hq : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  exact mem_baseSet_of_mem_chart hq

lemma frameMap_chartVector (X : (y : M) → TangentSpace I y) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    frameMap I x ((extChartAt I x).symm z) (chartVector X x z) =
      X ((extChartAt I x).symm z) := by
  have hq : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  have hb := mem_baseSet_of_mem_chart (I := I) hq
  simp only [frameMap, chartVector, Trivialization.symmL_apply _ hb,
    Trivialization.symm_apply_apply_mk _ hb]

lemma chartMetricForm_chartVectors
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (X Y : (y : M) → TangentSpace I y) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    chartMetricForm g x z (chartVector X x z) (chartVector Y x z) =
      g.inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
        (Y ((extChartAt I x).symm z)) := by
  change g.inner _ (frameMap I x _ (chartVector X x z))
    (frameMap I x _ (chartVector Y x z)) = _
  rw [frameMap_chartVector X x hz, frameMap_chartVector Y x hz]

section Flow

variable (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
    (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
    (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))

include hsm in
lemma chartMetricForm_contDiffOn {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
    ContDiffOn ℝ ∞ (chartMetricForm (g t) x) (extChartAt I x).target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact (coordMetric_contDiffOn g (Ico 0 T) hsm x u v).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht, hz⟩)

set_option synthInstance.maxHeartbeats 80000 in
include hsm in
/-- The scalar test-field jet hypothesis follows from eventual bounds on the
bilinear coordinate metric itself. -/
theorem pairing_jets_of_metric_form_jets (hT : 0 < T)
    (hjets : ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ,
      ∃ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ U,
        ‖iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ • chartMetricForm (g t) x y) z‖ ≤ B) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ 𝓝 (extChartAt I x₀ x₀), ∀ k : ℕ,
        ∃ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ U,
          ‖iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ *
            (g t).inner ((extChartAt I x₀).symm y) (X ((extChartAt I x₀).symm y))
              (Y ((extChartAt I x₀).symm y))) z‖ ≤ B := by
  intro X Y hX hY x₀
  obtain ⟨U, hU, hUB⟩ := hjets x₀
  have hV : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (hV.mem_nhds (mem_extChartAt_target x₀)))
  let K := closedBall (extChartAt I x₀ x₀) (ε / 2)
  have hKU : K ⊆ U ∩ (extChartAt I x₀).target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcoeff : ∀ k : ℕ, EndpointJet.Bounded T K (fun t z => iteratedFDeriv ℝ k
      (fun y => (4 * (T - t))⁻¹ • chartMetricForm (g t) x₀ y) z) := by
    intro k
    obtain ⟨B, hB⟩ := hUB k
    refine ⟨|B|, abs_nonneg B, ?_⟩
    filter_upwards [hB] with t ht z hz
    exact (ht z (hKU hz).1).trans (le_abs_self B)
  have hcoeffC : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞
      (fun y => (4 * (T - t))⁻¹ • chartMetricForm (g t) x₀ y) (extChartAt I x₀).target := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact (chartMetricForm_contDiffOn T g hsm ⟨ht.1.le, ht.2⟩ x₀).const_smul _
  have hpair := EndpointJet.Bounded.pairing_jets hV hK (hKU.trans inter_subset_right)
    hcoeffC (chartVector_contDiffOn X hX x₀) (chartVector_contDiffOn Y hY x₀) hcoeff
  refine ⟨K, closedBall_mem_nhds _ (half_pos hε), ?_⟩
  intro k
  obtain ⟨B, _, hB⟩ := hpair k
  refine ⟨B, ?_⟩
  filter_upwards [hB] with t ht z hz
  have he : (fun y => ((4 * (T - t))⁻¹ • chartMetricForm (g t) x₀ y)
      (chartVector X x₀ y) (chartVector Y x₀ y)) =ᶠ[𝓝 z]
      (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
        (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) := by
    filter_upwards [hV.mem_nhds (hKU hz).2] with y hy
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul,
      chartMetricForm_chartVectors (g t) X Y x₀ hy]
  rw [← (he.iteratedFDeriv ℝ k).self_of_nhds]
  exact ht z hz

end Flow

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
