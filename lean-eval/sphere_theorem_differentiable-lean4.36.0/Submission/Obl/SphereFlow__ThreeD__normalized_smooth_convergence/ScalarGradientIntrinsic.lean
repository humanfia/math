import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeBianchiCoordinates
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarGradientChart

/-! The intrinsic scalar gradient is bounded by the tracefree Ricci derivative norm. -/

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

lemma chart_contracted_bianchi (x : M) (k : Fin 3) :
    (2:ℝ) • (∑ i, ∑ l, chartInverseLocal b T g hsm x i l *
      covDerivativeTwo (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
        (chartRicciLocal b T g hsm x) i l k) =
    chartSpaceDer (I := I) b T x k (chartScalarLocal b T g hsm x) := by
  have hb := contracted_bianchi_abstract (chartSpaceDer (I := I) b T x) (chartSpaceDer_comm b T x)
    (chartMetricLocal b T g hsm x) (chartInverseLocal b T g hsm x)
    (chartMetricLocal_symm b T g hsm x) (chartInverseLocal_symm b T g hsm x)
    (chartMetricLocal_mul_inverse b T g hsm x) (chartInverseLocal_mul_metric b T g hsm x) k
  have he : (∑ i, ∑ l, chartInverseLocal b T g hsm x i l *
      covDerivativeTwo (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
        (chartRicciLocal b T g hsm x) i l k) =
      (1/2:ℝ) • chartSpaceDer (I := I) b T x k (chartScalarLocal b T g hsm x) := by
    simpa only [covDerivativeTwo, Finset.sum_add_distrib, sub_sub, chartGammaLocal, chartRicciLocal, chartScalarLocal] using hb
  rw [he, smul_smul]
  norm_num

lemma eval_chartScalar_gradient_sq_bound (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hg0 : ∀ i j, ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartMetricLocal b T g hsm x i j) = if i = j then 1 else 0) :
    (∑ i, (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartSpaceDer (I := I) b T x i (chartScalarLocal b T g hsm x)))^2) ≤
    108 * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartGradientNormLocal b T g hsm x) := by
  have hh := tracefree_first_derivative_bounds_at (chartSpaceDer (I := I) b T x)
    (chartGammaLocal b T g hsm x) (chartMetricLocal b T g hsm x) (chartInverseLocal b T g hsm x)
    (chartRicciLocal b T g hsm x) (chartScalarLocal b T g hsm x)
    (chartMetricLocal_compatible b T g hsm x) (chart_contracted_bianchi b T g hsm x)
    (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)) hg0
    (eval_chartInverseLocal_orthonormal b T g hsm x ht hg0)
  have hA : tracefreeTensor (chartMetricLocal b T g hsm x) (chartRicciLocal b T g hsm x)
      (chartScalarLocal b T g hsm x) = chartTracefreeLocal b T g hsm x := rfl
  dsimp only at hh
  rw [hA] at hh
  simpa only [tensorGradientSquare, chartGradientNormLocal] using hh.2.2

include hsm hcs htor hmet hR in
lemma intrinsic_scalar_gradient_sq_le (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) (v : TangentSpace I x) :
    (mvfderiv I (Sint b g R t) x v)^2 ≤
      108 * tracefreeRicciGradientNormSq b g c R t x * (g t).inner x v v := by
  obtain ⟨b', hb'⟩ := exists_orthonormal_chartMetricLocal T g hsm hn x ht
  let e : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
    frameBasis (I := I) b' x x (mem_chart_source H x)
  let a : Fin 3 → ℝ := e.repr v
  have ha : (∑ i, a i • e i) = v := e.sum_repr v
  have hdir := eval_chartScalar_direction b' T g c R hsm hcs htor hmet hR x ht a
  have hnorm := metric_frame_sum_sq b' T g hsm x ht hb' a
  change (g t).inner x (∑ i, a i • e i) (∑ i, a i • e i) = ∑ i, a i^2 at hnorm
  rw [ha] at hnorm
  change _ = mvfderiv I (Sint b' g R t) x (∑ i, a i • e i) at hdir
  rw [ha] at hdir
  have hsum := eval_chartScalar_gradient_sq_bound b' T g hsm x ht hb'
  rw [eval_chartGradientNormLocal b' T g c R hsm hcs htor hmet hR x ht,
    tracefreeRicciGradientNormSq_eq_basis b' g c R b] at hsum
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
    (fun i => ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartSpaceDer (I := I) b' T x i (chartScalarLocal b' T g hsm x)))
  rw [hdir, ← hnorm] at hCS
  have hnonneg : 0 ≤ (g t).inner x v v := by
    rw [hnorm]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hout := hCS.trans (mul_le_mul_of_nonneg_left hsum hnonneg)
  have he : Sint b' g R t = Sint b g R t := funext fun y => Sint_eq_basis b' g R b t y
  rw [he] at hout
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hout

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
