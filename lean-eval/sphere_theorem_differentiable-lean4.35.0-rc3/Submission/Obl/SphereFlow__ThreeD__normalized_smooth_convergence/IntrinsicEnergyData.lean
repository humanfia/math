import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BernsteinPointwise

/-! Intrinsic pointwise differential data supplied by a chosen coordinate basis. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ)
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

include hcs htor hmet hR in
lemma intrinsic_norm_data_of_local_estimates (hn : Module.finrank ℝ E = n)
    (b₀ : Module.Basis (Fin n) ℝ E) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (C : ℝ)
    (hU : ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTimeDer (I := I) T x (chartTracefreeNormLocal b T g hsm x)) ≤
      ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartTracefreeNormLocal b T g hsm x)) -
      2 * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartGradientNormLocal b T g hsm x) +
      C * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartTracefreeNormLocal b T g hsm x))
    (hV : ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTimeDer (I := I) T x (chartGradientNormLocal b T g hsm x)) ≤
      ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartGradientNormLocal b T g hsm x)) +
      C * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartGradientNormLocal b T g hsm x)) :
    ∃ du dv Lu Lv : ℝ,
      HasDerivAt (fun s => tracefreeRicciNormSq b₀ g R s x) du t ∧
      HasDerivAt (fun s => tracefreeRicciGradientNormSq b₀ g c R s x) dv t ∧
      du ≤ Lu - tracefreeRicciGradientNormSq b₀ g c R t x + C*tracefreeRicciNormSq b₀ g R t x ∧
      dv ≤ Lv + C*tracefreeRicciGradientNormSq b₀ g c R t x ∧
      ∀ α γ : ℝ,
        (∀ y, α*tracefreeRicciNormSq b₀ g R t y + γ*tracefreeRicciGradientNormSq b₀ g c R t y ≤
          α*tracefreeRicciNormSq b₀ g R t x + γ*tracefreeRicciGradientNormSq b₀ g c R t x) →
        α*Lu + γ*Lv ≤ 0 := by
  refine ⟨ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartTimeDer (I := I) T x (chartTracefreeNormLocal b T g hsm x)),
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartTimeDer (I := I) T x (chartGradientNormLocal b T g hsm x)),
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
        (chartInverseLocal b T g hsm x) (chartTracefreeNormLocal b T g hsm x)),
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
        (chartInverseLocal b T g hsm x) (chartGradientNormLocal b T g hsm x)), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [tracefreeRicciNormSq_eq_basis b g R b₀] using
      hasDerivAt_tracefreeRicciNormSq_chart b T g c R hsm hcs htor hmet hR x ht
  · simpa only [tracefreeRicciGradientNormSq_eq_basis b g c R b₀] using
      hasDerivAt_tracefreeRicciGradientNormSq_chart b T g c R hsm hcs htor hmet hR x ht
  · rw [eval_chartTracefreeNormLocal b T g c R hsm hcs htor hmet hR x ht,
      eval_chartGradientNormLocal b T g c R hsm hcs htor hmet hR x ht,
      tracefreeRicciNormSq_eq_basis b g R b₀,
      tracefreeRicciGradientNormSq_eq_basis b g c R b₀] at hU
    have hV0 := tracefreeRicciGradientNormSq_nonneg b₀ g c R hn t x
    linarith
  · simpa only [eval_chartGradientNormLocal b T g c R hsm hcs htor hmet hR x ht,
      tracefreeRicciGradientNormSq_eq_basis b g c R b₀] using hV
  · intro α γ hmax
    apply tracefreeRicci_norm_laplacian_combination_nonpos b T g c R hsm hcs htor hmet hR x ht α γ
    simpa only [tracefreeRicciNormSq_eq_basis b g R b₀,
      tracefreeRicciGradientNormSq_eq_basis b g c R b₀] using hmax

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
