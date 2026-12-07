import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricArrayJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCoordinateJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartFlow

/-! The actual metric compatibility equation supplies bounded fixed-chart metric jets. -/

open Bundle Set Filter Finset
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

noncomputable section

set_option maxHeartbeats 800000

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

noncomputable def chartGammaArray (x : M) (t : ℝ) (z : E) : Fin n → Fin n → Fin n → ℝ :=
  fun k i j => christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) k i j (t,z)

include hsm in
lemma chartGammaArray_contDiffOn (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartGammaArray b T g x p.1 p.2) (domT I T x) := by
  apply contDiffOn_pi.mpr
  intro k
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact christ_T_contDiffOn b T g hsm x k i j

include hsm in
lemma chartMetricArray_compatible (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {z : E} (hz : z ∈ (extChartAt I x).target) (i j k : Fin n) :
    fderiv ℝ (fun y => gco b g x j k (t,y)) z (b i) =
      ∑ l, (chartGammaArray b T g x t z l i j * gco b g x l k (t,z) +
        gco b g x j l (t,z) * chartGammaArray b T g x t z l i k) := by
  let q : flowChartOpen (I := I) T x := ⟨(t,z), ht, hz⟩
  let φ := ScalarChart.evalAt (flowChartOpen (I := I) T x) q
  have hg (a c : Fin n) : φ (chartMetricLocal b T g hsm x a c) = gco b g x a c (t,z) :=
    congrFun (val_chartMetricLocal b T g hsm x a c) q
  have hΓ (a c d : Fin n) : φ (chartGammaLocal b T g hsm x a c d) =
      chartGammaArray b T g x t z a c d :=
    congrFun (val_chartGammaLocal b T g hsm x a c d) q
  have hd : φ (chartSpaceDer (I := I) b T x i (chartMetricLocal b T g hsm x j k)) =
      fderiv ℝ (fun y => gco b g x j k (t,y)) z (b i) := by
    change ScalarChart.evalAt _ q (LocAlg.dDer _ ((0 : ℝ), b i) _) = _
    rw [ScalarChart.eval_derivative_of_eq (flowChartOpen_isOpen (I := I) T x)
      (flowChartOpen_subset (I := I) T x) _ _ (val_chartMetricLocal b T g hsm x j k)]
    exact pd_space_eq_D (D := Ico 0 T) (isOpen_extChartAt_target x) ⟨ht.1.le, ht.2⟩ hz
      ((gco_contDiffOn_T b T g hsm x j k).differentiableOn (by simp) (t,z)
        ⟨⟨ht.1.le, ht.2⟩, hz⟩) (b i)
  have hc := congrArg φ (chartMetricLocal_compatible b T g hsm x i j k)
  simpa only [map_sum, map_add, map_mul, hg, hΓ, hd] using hc

noncomputable def normalizedMetricArray (x : M) (t : ℝ) (z : E) : Fin n × Fin n → ℝ :=
  metricArrayEvaluation b ((4 * (T-t))⁻¹ • chartMetricForm (g t) x z)

lemma normalizedMetricArray_apply (x : M) (t : ℝ) (z : E) (p : Fin n × Fin n) :
    normalizedMetricArray b T g x t z p = (4 * (T-t))⁻¹ * gco b g x p.1 p.2 (t,z) := rfl

include hsm in
lemma normalizedMetricArray_contDiffOn (x : M) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiffOn ℝ ∞ (normalizedMetricArray b T g x t) (extChartAt I x).target := by
  exact (metricArrayEvaluation b).contDiff.comp_contDiffOn
    ((chartMetricForm_contDiffOn T g hsm ht x).const_smul _)

include hsm in
lemma normalizedMetricArray_compatible (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {z : E} (hz : z ∈ (extChartAt I x).target) (i : Fin n) (p : Fin n × Fin n) :
    fderiv ℝ (normalizedMetricArray b T g x t) z (b i) p = ∑ j,
      (chartGammaArray b T g x t z j i p.1 * normalizedMetricArray b T g x t z (j,p.2) +
       chartGammaArray b T g x t z j i p.2 * normalizedMetricArray b T g x t z (p.1,j)) := by
  have hd (a c : Fin n) : DifferentiableAt ℝ (fun y => gco b g x a c (t,y)) z := by
    have hh : ContDiffOn ℝ ∞ (fun y => gco b g x a c (t,y)) (extChartAt I x).target := by
      exact (gco_contDiffOn_T b T g hsm x a c).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun y hy => ⟨⟨ht.1.le, ht.2⟩, hy⟩)
    exact (hh.contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ (fun (y : E) (p : Fin n × Fin n) => (4 * (T-t))⁻¹ * gco b g x p.1 p.2 (t,y)) z (b i) p = _
  have hdN (p : Fin n × Fin n) : DifferentiableAt ℝ
      (fun y => (4 * (T-t))⁻¹ * gco b g x p.1 p.2 (t,y)) z :=
    (hd p.1 p.2).const_mul _
  rw [fderiv_pi hdN]
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_const_mul (hd p.1 p.2)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [chartMetricArray_compatible b T g hsm x ht hz i p.1 p.2, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [normalizedMetricArray_apply]
  ring

include hsm in
lemma bounded_normalized_metric_jets_of_connection (hT : 0 < T) (x : M)
    {K : Set E} (hKU : K ⊆ (extChartAt I x).target)
    (hΓ : ∀ m, EndpointJet.Bounded T K
      (fun t z => iteratedFDeriv ℝ m (chartGammaArray b T g x t) z))
    (hg : EndpointJet.Bounded T K
      (fun t z => (4 * (T-t))⁻¹ • chartMetricForm (g t) x z)) :
    ∀ m, EndpointJet.Bounded T K (fun t z => iteratedFDeriv ℝ m
      (fun y => (4 * (T-t))⁻¹ • chartMetricForm (g t) x y) z) := by
  have hU := isOpen_extChartAt_target (I := I) x
  have hΓc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (chartGammaArray b T g x t)
      (extChartAt I x).target := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact (chartGammaArray_contDiffOn b T g hsm x).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨⟨ht.1.le, ht.2⟩, hz⟩)
  have huc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (normalizedMetricArray b T g x t)
      (extChartAt I x).target := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact normalizedMetricArray_contDiffOn b T g hsm x ⟨ht.1.le, ht.2⟩
  have hd : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ (extChartAt I x).target, ∀ i p,
      fderiv ℝ (normalizedMetricArray b T g x t) z (b i) p = ∑ j,
        (chartGammaArray b T g x t z j i p.1 * normalizedMetricArray b T g x t z (j,p.2) +
         chartGammaArray b T g x t z j i p.2 * normalizedMetricArray b T g x t z (p.1,j)) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht z hz i p
    exact normalizedMetricArray_compatible b T g hsm x ht hz i p
  have hu : EndpointJet.Bounded T K (normalizedMetricArray b T g x) :=
    hg.linear_comp (metricArrayEvaluation b)
  have hb := bounded_metric_array_jets b (chartGammaArray b T g x)
    (normalizedMetricArray b T g x) hU hKU hΓc huc hd hΓ hu
  intro m
  have hr := (hb m).linear_jets (metricArrayReconstruction b) hU hKU huc m
  simpa only [normalizedMetricArray, metricArrayReconstruction_evaluation] using hr

end

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
