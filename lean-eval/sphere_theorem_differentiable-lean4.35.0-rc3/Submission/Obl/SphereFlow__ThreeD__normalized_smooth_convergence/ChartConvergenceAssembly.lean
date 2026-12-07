import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCompatibilityJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCoordinateBounds

/-! Assembly of common-neighbourhood test-field bounds from compact chart connection estimates. -/

open Bundle Set Filter Finset
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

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


noncomputable section

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

include hsm in
lemma normalized_metric_jets_of_connection_bounds (hT : 0 < T)
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      (4*(T-t))⁻¹*(g t).inner x v v ≤ C*(g 0).inner x v v)
    (hΓ : ∀ x : M, ∀ K : Set E, IsCompact K → K ⊆ (extChartAt I x).target →
      ∀ k : ℕ, EndpointJet.Bounded T K
        (fun t z => iteratedFDeriv ℝ k (chartGammaArray b T g x t) z)) :
    ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ B : ℝ,
      ∀ᶠ t in 𝓝[<] T, ∀ z ∈ U, ‖iteratedFDeriv ℝ k
        (fun y => (4*(T-t))⁻¹ • chartMetricForm (g t) x y) z‖ ≤ B := by
  intro x
  have hU := (isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  let K := Metric.closedBall (extChartAt I x x) (ε/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ (extChartAt I x).target :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hg := bounded_normalized_chartMetricForm T g hsm hT hC hupper x hK hKU
  have hj := bounded_normalized_metric_jets_of_connection b T g hsm hT x hKU
    (hΓ x K hK hKU) hg
  refine ⟨K,Metric.closedBall_mem_nhds _ (half_pos hε),?_⟩
  intro k
  obtain ⟨B,_,hB⟩ := hj k
  exact ⟨B,hB⟩

include hsm in
lemma normalized_pairing_jets_of_connection_bounds (hT : 0 < T)
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      (4*(T-t))⁻¹*(g t).inner x v v ≤ C*(g 0).inner x v v)
    (hΓ : ∀ x : M, ∀ K : Set E, IsCompact K → K ⊆ (extChartAt I x).target →
      ∀ k : ℕ, EndpointJet.Bounded T K
        (fun t z => iteratedFDeriv ℝ k (chartGammaArray b T g x t) z)) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ B : ℝ,
        ∀ᶠ t in 𝓝[<] T, ∀ z ∈ U, ‖iteratedFDeriv ℝ k
          (fun y => (4*(T-t))⁻¹*(g t).inner ((extChartAt I x).symm y)
            (X ((extChartAt I x).symm y)) (Y ((extChartAt I x).symm y))) z‖ ≤ B :=
  pairing_jets_of_metric_form_jets T g hsm hT
    (normalized_metric_jets_of_connection_bounds b T g hsm hT hC hupper hΓ)

end

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
