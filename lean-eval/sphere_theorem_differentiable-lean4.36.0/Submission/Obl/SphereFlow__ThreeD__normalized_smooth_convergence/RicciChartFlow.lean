import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartAlgebra
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateRicciEvolution

/-! Metric compatibility and the Ricci flow equation in the local smooth algebra. -/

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

lemma chartSpaceDer_comm (x : M) (i j : Fin n)
    (f : LocAlg.smoothAlg (flowChartOpen (I := I) T x)) :
    chartSpaceDer (I := I) b T x i (chartSpaceDer (I := I) b T x j f) =
      chartSpaceDer (I := I) b T x j (chartSpaceDer (I := I) b T x i f) :=
  LocAlg.dDer_comm _ _ _ _

lemma chartTimeDer_comm (x : M) (i : Fin n)
    (f : LocAlg.smoothAlg (flowChartOpen (I := I) T x)) :
    chartTimeDer (I := I) T x (chartSpaceDer (I := I) b T x i f) =
      chartSpaceDer (I := I) b T x i (chartTimeDer (I := I) T x f) :=
  LocAlg.dDer_comm _ _ _ _

lemma chartMetricLocal_symm (x : M) (i j : Fin n) :
    chartMetricLocal b T g hsm x i j = chartMetricLocal b T g hsm x j i :=
  LocAlg.gLoc_symm _ (fun i j p _ => gco_symm b g x i j p) i j

lemma chartInverseLocal_symm (x : M) (i j : Fin n) :
    chartInverseLocal b T g hsm x i j = chartInverseLocal b T g hsm x j i :=
  LocAlg.PLoc_symm _ _ (fun i j p _ => gco_symm b g x i j p) i j

lemma chartMetricLocal_mul_inverse (x : M) (i j : Fin n) :
    ∑ k, chartMetricLocal b T g hsm x i k * chartInverseLocal b T g hsm x k j =
      if i = j then 1 else 0 := LocAlg.gLoc_mul_PLoc _ _ i j

lemma chartInverseLocal_mul_metric (x : M) (i j : Fin n) :
    ∑ k, chartInverseLocal b T g hsm x i k * chartMetricLocal b T g hsm x k j =
      if i = j then 1 else 0 := LocAlg.PLoc_mul_gLoc _ _ i j

lemma chartGammaLocal_symm (x : M) (k i j : Fin n) :
    chartGammaLocal b T g hsm x k i j = chartGammaLocal b T g hsm x k j i :=
  BianchiAux.christ_symm (chartSpaceDer (I := I) b T x) _ _ (chartMetricLocal_symm b T g hsm x) k i j

lemma chartRicciLocal_symm (x : M) (i j : Fin n) :
    chartRicciLocal b T g hsm x i j = chartRicciLocal b T g hsm x j i :=
  ricci_symm_abstract (chartSpaceDer (I := I) b T x) (chartSpaceDer_comm b T x)
    _ _ (chartMetricLocal_symm b T g hsm x) (chartInverseLocal_symm b T g hsm x)
    (chartMetricLocal_mul_inverse b T g hsm x) (chartInverseLocal_mul_metric b T g hsm x) i j

lemma chartMetricLocal_compatible (x : M) (m i j : Fin n) :
    chartSpaceDer (I := I) b T x m (chartMetricLocal b T g hsm x i j) =
      ∑ k, (chartGammaLocal b T g hsm x k m i * chartMetricLocal b T g hsm x k j +
        chartMetricLocal b T g hsm x i k * chartGammaLocal b T g hsm x k m j) :=
  christ_metric_compatible (chartSpaceDer (I := I) b T x) _ _
    (chartMetricLocal_symm b T g hsm x) (chartInverseLocal_symm b T g hsm x)
    (chartMetricLocal_mul_inverse b T g hsm x) (chartInverseLocal_mul_metric b T g hsm x) m i j

lemma chartInverseLocal_compatible (x : M) (m i j : Fin n) :
    chartSpaceDer (I := I) b T x m (chartInverseLocal b T g hsm x i j) =
      -∑ k, (chartInverseLocal b T g hsm x k j * chartGammaLocal b T g hsm x i m k +
        chartInverseLocal b T g hsm x i k * chartGammaLocal b T g hsm x j m k) :=
  christ_inverse_compatible (chartSpaceDer (I := I) b T x) _ _
    (chartMetricLocal_symm b T g hsm x) (chartInverseLocal_symm b T g hsm x)
    (chartMetricLocal_mul_inverse b T g hsm x) (chartInverseLocal_mul_metric b T g hsm x) m i j

variable (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)

include hcs htor hmet hR hev in
lemma chartMetricLocal_flow (x : M) (i j : Fin n) :
    chartTimeDer (I := I) T x (chartMetricLocal b T g hsm x i j) =
      -2 * chartRicciLocal b T g hsm x i j := by
  have he : chartTimeDer (I := I) T x (chartMetricLocal b T g hsm x i j) =
      -(chartRicciLocal b T g hsm x i j + chartRicciLocal b T g hsm x j i) := by
    apply LocAlg.eq_of_val_eq
    rw [map_neg, map_add, val_chartRicciLocal, val_chartRicciLocal]
    unfold chartTimeDer
    rw [ScalarChart.val_derivative_of_eq (flowChartOpen_isOpen (I := I) T x)
      (flowChartOpen_subset (I := I) T x) _ _ (val_chartMetricLocal b T g hsm x i j)]
    funext q
    simpa only [LocAlg.resU_apply, Pi.neg_apply, Pi.add_apply] using
      gco_flow_T b T g c R hsm hcs htor hmet hR hev x q
        (flowChartOpen_subset (I := I) T x q.2) i j
  rw [he, chartRicciLocal_symm b T g hsm x j i]
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
