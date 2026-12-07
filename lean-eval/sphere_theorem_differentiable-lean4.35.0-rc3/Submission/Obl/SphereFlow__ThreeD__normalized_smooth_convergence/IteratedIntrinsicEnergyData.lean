import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedTensorChartCalculus

/-! All-order intrinsic differential data, allowing separate reaction and source terms. -/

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
lemma intrinsic_iterated_norm_data_of_local_estimates (hn : Module.finrank ℝ E = n)
    (b₀ : Module.Basis (Fin n) ℝ E) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (k : ℕ) (Cu Cv Fu Fv : ℝ)
    (hU : ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTimeDer (I := I) T x (chartIteratedNormLocal b T g hsm x k)) ≤
      ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartIteratedNormLocal b T g hsm x k)) -
      2 * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartIteratedNormLocal b T g hsm x (k+1)) +
      Cu * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartIteratedNormLocal b T g hsm x k) + Fu)
    (hV : ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTimeDer (I := I) T x (chartIteratedNormLocal b T g hsm x (k+1))) ≤
      ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartIteratedNormLocal b T g hsm x (k+1))) +
      Cv * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartIteratedNormLocal b T g hsm x (k+1)) + Fv) :
    ∃ du dv Lu Lv : ℝ,
      HasDerivAt (fun s => iteratedTracefreeRicciNormSq b₀ g c R k s x) du t ∧
      HasDerivAt (fun s => iteratedTracefreeRicciNormSq b₀ g c R (k+1) s x) dv t ∧
      du ≤ Lu - iteratedTracefreeRicciNormSq b₀ g c R (k+1) t x + Cu*iteratedTracefreeRicciNormSq b₀ g c R k t x + Fu ∧
      dv ≤ Lv + Cv*iteratedTracefreeRicciNormSq b₀ g c R (k+1) t x + Fv ∧
      ∀ α γ : ℝ,
        (∀ y, α*iteratedTracefreeRicciNormSq b₀ g c R k t y + γ*iteratedTracefreeRicciNormSq b₀ g c R (k+1) t y ≤
          α*iteratedTracefreeRicciNormSq b₀ g c R k t x + γ*iteratedTracefreeRicciNormSq b₀ g c R (k+1) t x) →
        α*Lu + γ*Lv ≤ 0 := by
  refine ⟨ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartTimeDer (I := I) T x (chartIteratedNormLocal b T g hsm x k)),
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartTimeDer (I := I) T x (chartIteratedNormLocal b T g hsm x (k+1))),
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
        (chartInverseLocal b T g hsm x) (chartIteratedNormLocal b T g hsm x k)),
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
        (chartInverseLocal b T g hsm x) (chartIteratedNormLocal b T g hsm x (k+1))), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [iteratedTracefreeRicciNormSq_eq_basis b g c R b₀ k] using
      hasDerivAt_iteratedTracefreeRicciNormSq_chart b T g c R hsm hcs htor hmet hR k x ht
  · simpa only [iteratedTracefreeRicciNormSq_eq_basis b g c R b₀ (k+1)] using
      hasDerivAt_iteratedTracefreeRicciNormSq_chart b T g c R hsm hcs htor hmet hR (k+1) x ht
  · rw [eval_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR k x ht,
      eval_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR (k+1) x ht,
      iteratedTracefreeRicciNormSq_eq_basis b g c R b₀ k,
      iteratedTracefreeRicciNormSq_eq_basis b g c R b₀ (k+1)] at hU
    have hV0 := iteratedTracefreeRicciNormSq_nonneg b₀ g c R hn (k+1) t x
    linarith
  · simpa only [eval_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR (k+1) x ht,
      iteratedTracefreeRicciNormSq_eq_basis b g c R b₀ (k+1)] using hV
  · intro α γ hmax
    apply iteratedTracefreeRicci_norm_laplacian_combination_nonpos b T g c R hsm hcs htor hmet hR k (k+1) x ht α γ
    simpa only [iteratedTracefreeRicciNormSq_eq_basis b g c R b₀ k,
      iteratedTracefreeRicciNormSq_eq_basis b g c R b₀ (k+1)] using hmax

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
