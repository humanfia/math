import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartCalculus

/-! Coordinate derivatives of scalar curvature and arbitrary tangent directions. -/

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
lemma eval_chartScalarDerivativeLocal (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin n) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartSpaceDer (I := I) b T x i (chartScalarLocal b T g hsm x)) =
    mvfderiv I (Sint b g R t) x (frameBasis (I := I) b x x (mem_chart_source H x) i) := by
  let f := scal (DcoT I b T x) (gco b g x) (invMat (gco b g x))
  have hfs : ContDiffOn ℝ ∞ f (domT I T x) := ScoT_contDiffOn b T g hsm x
  have hc : ContDiffOn ℝ ∞ (fun z => f (t,z)) (extChartAt I x).target :=
    hfs.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨⟨ht.1.le,ht.2⟩,hz⟩)
  have hd : DifferentiableAt ℝ (fun z => f (t,z)) (extChartAt I x x) :=
    (hc.contDiffAt ((isOpen_target x).mem_nhds (mem_extChartAt_target x))).differentiableAt (by simp)
  have hF : Sint b g R t =ᶠ[𝓝 x] (fun z => f (t,z)) ∘ extChartAt I x := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    exact Sint_eq_T b T g c R hsm hcs htor hmet hR x ⟨ht.1.le, ht.2⟩ hy
  have he := ScalarChart.eval_derivative_of_eq (flowChartOpen_isOpen (I := I) T x)
    (flowChartOpen_subset (I := I) T x) (chartScalarLocal b T g hsm x) f
    (val_chartScalarLocal b T g hsm x) ((0 : ℝ), b i) (flowChartPoint (I := I) T x ht)
  unfold chartSpaceDer
  refine he.trans ?_
  have hp := pd_space_eq_D (D := Ico 0 T) (isOpen_target (I := I) x) (t := t) ⟨ht.1.le,ht.2⟩
    (mem_extChartAt_target x) (hfs.differentiableOn (by simp) _ ⟨⟨ht.1.le,ht.2⟩,mem_extChartAt_target x⟩) (b i)
  refine hp.trans ?_
  simpa only [frameBasis_apply] using
    (crl_mvfderiv_frame (I := I) (mem_chart_source H x) hd hF (b i)).symm

include hcs htor hmet hR in
lemma eval_chartScalar_direction (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (a : Fin n → ℝ) :
    (∑ i, a i * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartSpaceDer (I := I) b T x i (chartScalarLocal b T g hsm x))) =
    mvfderiv I (Sint b g R t) x (∑ i, a i • frameBasis (I := I) b x x (mem_chart_source H x) i) := by
  simp only [eval_chartScalarDerivativeLocal b T g c R hsm hcs htor hmet hR x ht]
  let L : E →ₗ[ℝ] ℝ := (mvfderiv I (Sint b g R t) x).toLinearMap
  change (∑ i, a i * L (frameBasis (I := I) b x x (mem_chart_source H x) i)) =
    L (∑ i, a i • frameBasis (I := I) b x x (mem_chart_source H x) i)
  simp only [map_sum, map_smul, smul_eq_mul]

lemma metric_frame_sum_sq (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hg0 : ∀ i j, ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartMetricLocal b T g hsm x i j) = if i = j then 1 else 0) (a : Fin n → ℝ) :
    (g t).inner x (∑ i, a i • frameBasis (I := I) b x x (mem_chart_source H x) i)
      (∑ i, a i • frameBasis (I := I) b x x (mem_chart_source H x) i) = ∑ i, a i ^ 2 := by
  classical
  have he (i j : Fin n) : (g t).inner x (frameBasis (I := I) b x x (mem_chart_source H x) i)
      (frameBasis (I := I) b x x (mem_chart_source H x) j) = if i = j then 1 else 0 := by
    rw [← eval_chartMetricLocal b T g hsm x ht, hg0]
  let G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := bil (E := E) ((g t).inner x)
  change G (∑ i, a i • frameBasis (I := I) b x x (mem_chart_source H x) i)
    (∑ i, a i • frameBasis (I := I) b x x (mem_chart_source H x) i) = _
  have he' (i j : Fin n) : G (frameBasis (I := I) b x x (mem_chart_source H x) i)
      (frameBasis (I := I) b x x (mem_chart_source H x) j) = if i = j then 1 else 0 := he i j
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, he', mul_ite, mul_one, mul_zero, Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_two]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
