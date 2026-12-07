import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateEnergyNamed
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IntrinsicEnergyData
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IntrinsicNormDecay
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarGradientIntrinsic
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ChartOrthonormal
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeNorm
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TraceEstimates

/-! Bounds for the actual curvature coefficients in a pointwise orthonormal chart. -/

open Bundle Set Filter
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

set_option maxHeartbeats 400000 in
include hsm hcs htor hmet hR hev in
lemma intrinsic_energy_data (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hdiag : ∀ v : TangentSpace I x, |ricInt (R t) x v v| ≤ (T-t)⁻¹ * (g t).inner x v v) :
    ∃ du dv Lu Lv : ℝ,
      HasDerivAt (fun s => tracefreeRicciNormSq b g R s x) du t ∧
      HasDerivAt (fun s => tracefreeRicciGradientNormSq b g c R s x) dv t ∧
      du ≤ Lu - tracefreeRicciGradientNormSq b g c R t x +
        2400000/(T-t)*tracefreeRicciNormSq b g R t x ∧
      dv ≤ Lv + 2400000/(T-t)*tracefreeRicciGradientNormSq b g c R t x ∧
      ∀ α γ : ℝ,
        (∀ y, α*tracefreeRicciNormSq b g R t y + γ*tracefreeRicciGradientNormSq b g c R t y ≤
          α*tracefreeRicciNormSq b g R t x + γ*tracefreeRicciGradientNormSq b g c R t x) →
        α*Lu + γ*Lv ≤ 0 := by
  classical
  obtain ⟨b', hg0⟩ := exists_orthonormal_chartMetricLocal T g hsm hn x ht
  have hr : 0 < T-t := sub_pos.mpr ht.2
  have hD : 0 ≤ (T-t)⁻¹ := inv_nonneg.mpr hr.le
  have hRc := eval_chartRicciLocal_bound b' T g c R hsm hcs htor hmet hR x ht hdiag hg0
  have hS := eval_chartScalarLocal_bound b' T g hsm x ht hg0 hRc
  have hA := eval_chartTracefreeLocal_bound b' T g hsm rfl x ht hD hg0 hRc
  have hpair := coordinate_tracefree_energy_pair_named
    (chartSpaceDer (I := I) b' T x) (chartTimeDer (I := I) T x)
    (chartSpaceDer_comm b' T x) (chartTimeDer_comm b' T x)
    (chartMetricLocal b' T g hsm x) (chartInverseLocal b' T g hsm x)
    (chartMetricLocal_symm b' T g hsm x) (chartInverseLocal_symm b' T g hsm x)
    (chartMetricLocal_mul_inverse b' T g hsm x) (chartInverseLocal_mul_metric b' T g hsm x)
    (chartGammaLocal b' T g hsm x) (chartRicciLocal b' T g hsm x) (chartScalarLocal b' T g hsm x)
    (chartTracefreeLocal b' T g hsm x) (chartTracefreeNormLocal b' T g hsm x)
    (chartGradientNormLocal b' T g hsm x) rfl rfl rfl rfl rfl rfl
    (chartMetricLocal_flow b' T g c R hsm hcs htor hmet hR hev x)
    (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)) hg0
    (eval_chartInverseLocal_orthonormal b' T g hsm x ht hg0)
    (C := 3*(T-t)⁻¹) (mul_nonneg (by norm_num) hD)
    (fun i j => (hRc i j).trans (by linarith only [hD]))
    (by convert hS using 1 <;> rfl)
    (fun i j => (hA i j).trans (by linarith only [hD]))
  apply intrinsic_norm_data_of_local_estimates b' T g c R hsm hcs htor hmet hR hn b x ht
    (2400000/(T-t))
  · have hU := hpair.1
    have hnonneg : 0 ≤ ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTracefreeNormLocal b' T g hsm x) := by
      rw [eval_chartTracefreeNormLocal b' T g c R hsm hcs htor hmet hR x ht]
      exact tracefreeRicciNormSq_nonneg b' g R hn t x
    have hm := mul_nonneg hD hnonneg
    simp only [div_eq_mul_inv]
    nlinarith only [hU, hm]
  · convert hpair.2 using 1 <;> ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
