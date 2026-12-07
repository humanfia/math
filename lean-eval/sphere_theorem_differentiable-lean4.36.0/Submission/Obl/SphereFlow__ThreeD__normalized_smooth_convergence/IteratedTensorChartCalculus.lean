import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedTensorChartAlgebra
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartCalculus

/-! Time derivatives and the spatial maximum principle for the actual Ricci norms. -/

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
lemma hasDerivAt_iteratedTracefreeRicciNormSq_chart (k : ℕ) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => iteratedTracefreeRicciNormSq b g c R k s x)
      (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTimeDer (I := I) T x (chartIteratedNormLocal b T g hsm x k))) t := by
  have hh := ScalarChart.hasDerivAt_of_val_eq (flowChartOpen_isOpen (I := I) T x)
    (flowChartOpen_subset (I := I) T x) (chartIteratedNormLocal b T g hsm x k) _
    ((fun x => val_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR x k) x)
    (iteratedTracefreeRicciNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR k x)
    (flowChartPoint (I := I) T x ht) (Ico_mem_nhds ht.1 ht.2)
  simpa only [flowChartPoint, chartTimeDer, extChartAt_to_inv] using hh

include hcs htor hmet hR in
lemma iteratedTracefreeRicci_norm_laplacian_combination_nonpos (k l : ℕ) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (α β : ℝ)
    (hmax : ∀ y, α * iteratedTracefreeRicciNormSq b g c R k t y + β * iteratedTracefreeRicciNormSq b g c R l t y ≤
      α * iteratedTracefreeRicciNormSq b g c R k t x + β * iteratedTracefreeRicciNormSq b g c R l t x) :
    α * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartIteratedNormLocal b T g hsm x k)) +
    β * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartIteratedNormLocal b T g hsm x l)) ≤ 0 := by
  let f := fun p : ℝ × E => α * iteratedTracefreeRicciNormSq b g c R k p.1 ((extChartAt I x).symm p.2) +
    β * iteratedTracefreeRicciNormSq b g c R l p.1 ((extChartAt I x).symm p.2)
  let F := α • chartIteratedNormLocal b T g hsm x k + β • chartIteratedNormLocal b T g hsm x l
  have hF : (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val F =
      LocAlg.resU (flowChartOpen (I := I) T x) f := by
    simp only [F, map_add, map_smul, (fun x => val_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR x k),
      (fun x => val_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR x l)]
    rfl
  have hf : ContDiffOn ℝ ∞ f (domT I T x) :=
    (contDiffOn_const.mul (iteratedTracefreeRicciNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR k x)).add
      (contDiffOn_const.mul (iteratedTracefreeRicciNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR l x))
  have hP : (Matrix.of fun i j => ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartInverseLocal b T g hsm x i j)).PosDef := by
    convert (gram_posDef_of_mem b g x (p := (t, extChartAt I x x)) (mem_extChartAt_target x)).inv using 1
    ext i j
    rfl
  have hlocal : IsLocalMax (fun z => f (t,z)) (extChartAt I x x) := by
    apply Filter.Eventually.of_forall
    intro z
    simpa only [f, extChartAt_to_inv] using hmax ((extChartAt I x).symm z)
  have hh := ScalarChart.scalarLap_nonpos_of_val_eq (uniqueDiffOn_Ico 0 T)
    (isOpen_target (I := I) x) (flowChartOpen_isOpen (I := I) T x)
    (flowChartOpen_subset (I := I) T x) b (chartGammaLocal b T g hsm x)
    (chartInverseLocal b T g hsm x) F f hF hf (flowChartPoint (I := I) T x ht) hP hlocal
  unfold chartSpaceDer
  simpa only [F, scalarLap_linear_combination, map_add, map_smul, smul_eq_mul] using hh

include hcs htor hmet hR in
lemma eval_chartIteratedNormLocal (k : ℕ) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartIteratedNormLocal b T g hsm x k) =
      iteratedTracefreeRicciNormSq b g c R k t x := by
  change (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val
    (chartIteratedNormLocal b T g hsm x k) (flowChartPoint (I := I) T x ht) = _
  have he := congrFun ((fun x => val_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR x k) x)
    (flowChartPoint (I := I) T x ht)
  simpa only [LocAlg.resU_apply, flowChartPoint, extChartAt_to_inv] using he

include hsm hcs htor hmet hR in
lemma iteratedTracefreeRicciNormSq_one {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    iteratedTracefreeRicciNormSq b g c R 1 t x = tracefreeRicciGradientNormSq b g c R t x := by
  rw [← eval_chartIteratedNormLocal b T g c R hsm hcs htor hmet hR 1 x ht,
    ← eval_chartGradientNormLocal b T g c R hsm hcs htor hmet hR x ht]
  rfl

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
