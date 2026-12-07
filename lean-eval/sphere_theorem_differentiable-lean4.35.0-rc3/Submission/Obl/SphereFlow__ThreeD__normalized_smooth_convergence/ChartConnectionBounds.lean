import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ConnectionArrayRepresentation
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalConnectionPower
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ChartCoefficientBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ChartTracefreeDecay
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCompatibilityJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarGradientIntrinsic

/-! Every fixed-chart connection derivative is bounded under the intrinsic decay tower. -/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
  (hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞))
  (htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0)
  (hmet : ∀ t ∈ Ico 0 T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (g t)) (c t))
  (hR : ∀ t ∈ Ico 0 T, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)




variable (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)

set_option maxHeartbeats 1200000 in
include hsm hcs htor hmet hR hev in
theorem bounded_chart_connection_jets_of_intrinsic_decay
    (hn : Module.finrank ℝ E = 3) (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ)
    (hlower : ∀ t ∈ Ico 0 T, ∀ y (v : TangentSpace I y),
      κ*(g 0).inner y v v ≤ (4*(T-t))⁻¹*(g t).inner y v v)
    (x : M) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (extChartAt I x).target)
    (hg : EndpointJet.Bounded T K (fun t z => (4*(T-t))⁻¹ • chartMetricForm (g t) x z))
    {β : ℝ} (hβ : 0 < β)
    (hdecay : ∀ k : ℕ, 0 < k → ∃ a ∈ Ioo 0 T, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico a T, ∀ y, iteratedTracefreeRicciNormSq b g c R k t y ≤ B*(T-t)^(β-2-k)) :
    ∀ m : ℕ, EndpointJet.Bounded T K
      (fun t z => iteratedFDeriv ℝ m (chartGammaArray b T g x t) z) := by
  have hm := local_chart_metric_inverse_bounds b T g hsm hn (by norm_num) hT hκ hlower x hK hKU hg
  have ht : ∀ n : ℕ, ∃ B α : ℝ, 0 ≤ B ∧ 0 < α ∧
      ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ p,
        |localArray (chartIteratedTracefreeLocal b T g hsm x (1+n)) (t,z) p| ≤ B*(T-t)^α := by
    intro n
    obtain ⟨B,hB,hb⟩ := chart_iterated_tracefree_power_bound b T g c R hsm hcs htor hmet hR
      hn x hKU hg (1+n) (hdecay (1+n) (by omega))
    exact ⟨B,β/2,hB,half_pos hβ,hb⟩
  have hp := local_connection_variation_power_of_tracefree
    (chartSpaceDer (I := I) b T x) (chartTimeDer (I := I) T x)
    (chartTimeDer_comm b T x)
    (chartMetricLocal b T g hsm x) (chartInverseLocal b T g hsm x)
    (chartRicciLocal b T g hsm x) (chartScalarLocal b T g hsm x)
    (chartMetricLocal_symm b T g hsm x) (chartInverseLocal_mul_metric b T g hsm x)
    (chartGammaLocal b T g hsm x) (chartGammaLocal_symm b T g hsm x)
    (chartMetricLocal_compatible b T g hsm x) (chartInverseLocal_compatible b T g hsm x)
    (chartMetricLocal_flow b T g c R hsm hcs htor hmet hR hev x)
    (chart_contracted_bianchi b T g hsm x) hT hKU hm ht
  have hU := isOpen_extChartAt_target (I := I) x
  have hb := bounded_local_connection_jets_of_variation_power b hT hU hK hKU
    (chartGammaLocal b T g hsm x) hp
  let γ := fun p : Fin 3 × (Fin 3 × Fin 3) => chartGammaLocal b T g hsm x p.2.1 p.1 p.2.2
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) (z : E) (hz : z ∈ (extChartAt I x).target) :
      connectionArraySymbols 3 (localArray γ (t,z)) = chartGammaArray b T g x t z := by
    funext i j k
    change localArray γ (t,z) (j,(i,k)) = _
    rw [localArray_eval γ ⟨(t,z),ht,hz⟩]
    exact congrFun (val_chartGammaLocal b T g hsm x i j k) ⟨(t,z),ht,hz⟩
  intro m
  apply (hb m).of_le
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht z hz
  have heq : chartGammaArray b T g x t =ᶠ[𝓝 z]
      (fun y => connectionArraySymbols 3 (localArray γ (t,y))) := by
    filter_upwards [hU.mem_nhds (hKU hz)] with y hy
    exact (he t ht y hy).symm
  rw [(heq.iteratedFDeriv ℝ m).self_of_nhds]
  exact le_rfl

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
