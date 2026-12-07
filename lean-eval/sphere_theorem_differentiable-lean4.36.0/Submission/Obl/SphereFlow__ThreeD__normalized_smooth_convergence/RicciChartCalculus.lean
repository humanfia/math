import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartAlgebra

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

/-- Scalar diffusion is linear in constant real weights. -/
lemma scalarLap_linear_combination {A : Type*} [CommRing A] [Algebra ℝ A]
    {ι : Type*} [Fintype ι] (d : ι → Derivation ℝ A A)
    (Γ : ι → ι → ι → A) (P : ι → ι → A) (f h : A) (α β : ℝ) :
    scalarLap d Γ P (α • f + β • h) =
      α • scalarLap d Γ P f + β • scalarLap d Γ P h := by
  simp only [scalarLap, map_add, Derivation.map_smul, mul_add, Finset.sum_add_distrib,
    mul_smul_comm, ← Finset.smul_sum, ← smul_sub, add_sub_add_comm]

/-- Evaluation at the centre of a space-time chart. -/
noncomputable def flowChartPoint (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) : flowChartOpen (I := I) T x :=
  ⟨(t, extChartAt I x x), ht, mem_extChartAt_target x⟩

include hcs htor hmet hR in
lemma hasDerivAt_tracefreeRicciNormSq_chart (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => tracefreeRicciNormSq b g R s x)
      (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTimeDer (I := I) T x (chartTracefreeNormLocal b T g hsm x))) t := by
  have hh := ScalarChart.hasDerivAt_of_val_eq (flowChartOpen_isOpen (I := I) T x)
    (flowChartOpen_subset (I := I) T x) (chartTracefreeNormLocal b T g hsm x) _
    (val_chartTracefreeNormLocal b T g c R hsm hcs htor hmet hR x)
    (tracefreeRicciNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR x)
    (flowChartPoint (I := I) T x ht) (Ico_mem_nhds ht.1 ht.2)
  simpa only [flowChartPoint, chartTimeDer, extChartAt_to_inv] using hh

include hcs htor hmet hR in
lemma hasDerivAt_tracefreeRicciGradientNormSq_chart (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => tracefreeRicciGradientNormSq b g c R s x)
      (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (chartTimeDer (I := I) T x (chartGradientNormLocal b T g hsm x))) t := by
  have hh := ScalarChart.hasDerivAt_of_val_eq (flowChartOpen_isOpen (I := I) T x)
    (flowChartOpen_subset (I := I) T x) (chartGradientNormLocal b T g hsm x) _
    (val_chartGradientNormLocal b T g c R hsm hcs htor hmet hR x)
    (tracefreeRicciGradientNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR x)
    (flowChartPoint (I := I) T x ht) (Ico_mem_nhds ht.1 ht.2)
  simpa only [flowChartPoint, chartTimeDer, extChartAt_to_inv] using hh

include hcs htor hmet hR in
lemma tracefreeRicci_norm_laplacian_combination_nonpos (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (α β : ℝ)
    (hmax : ∀ y, α * tracefreeRicciNormSq b g R t y + β * tracefreeRicciGradientNormSq b g c R t y ≤
      α * tracefreeRicciNormSq b g R t x + β * tracefreeRicciGradientNormSq b g c R t x) :
    α * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartTracefreeNormLocal b T g hsm x)) +
    β * ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
        (scalarLap (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x)
          (chartInverseLocal b T g hsm x) (chartGradientNormLocal b T g hsm x)) ≤ 0 := by
  let f := fun p : ℝ × E => α * tracefreeRicciNormSq b g R p.1 ((extChartAt I x).symm p.2) +
    β * tracefreeRicciGradientNormSq b g c R p.1 ((extChartAt I x).symm p.2)
  let F := α • chartTracefreeNormLocal b T g hsm x + β • chartGradientNormLocal b T g hsm x
  have hF : (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val F =
      LocAlg.resU (flowChartOpen (I := I) T x) f := by
    simp only [F, map_add, map_smul, val_chartTracefreeNormLocal b T g c R hsm hcs htor hmet hR,
      val_chartGradientNormLocal b T g c R hsm hcs htor hmet hR]
    rfl
  have hf : ContDiffOn ℝ ∞ f (domT I T x) :=
    (contDiffOn_const.mul (tracefreeRicciNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR x)).add
      (contDiffOn_const.mul (tracefreeRicciGradientNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR x))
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

lemma eval_chartMetricLocal (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (i j : Fin n) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartMetricLocal b T g hsm x i j) =
      (g t).inner x (frameBasis (I := I) b x x (mem_chart_source H x) i)
        (frameBasis (I := I) b x x (mem_chart_source H x) j) :=
  gco_eq_frame b g x t (mem_chart_source H x) i j

include hcs htor hmet hR in
lemma eval_chartRicciLocal (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (i j : Fin n) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartRicciLocal b T g hsm x i j) =
      ricInt (R t) x (frameBasis (I := I) b x x (mem_chart_source H x) i)
        (frameBasis (I := I) b x x (mem_chart_source H x) j) := by
  have he := congrFun (val_chartRicciLocal b T g hsm x i j) (flowChartPoint (I := I) T x ht)
  refine he.trans ?_
  simpa only [LocAlg.resU_apply, flowChartPoint, frameBasis_apply] using
    (ricInt_frame_T b T g c R hsm hcs htor hmet hR x ⟨ht.1.le, ht.2⟩
      (mem_chart_source H x) i j).symm

include hcs htor hmet hR in
lemma eval_chartScalarLocal (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartScalarLocal b T g hsm x) =
      Sint b g R t x := by
  have he := congrFun (val_chartScalarLocal b T g hsm x) (flowChartPoint (I := I) T x ht)
  refine he.trans ?_
  exact (Sint_eq_T b T g c R hsm hcs htor hmet hR x ⟨ht.1.le, ht.2⟩ (mem_chart_source H x)).symm

include hcs htor hmet hR in
lemma eval_chartTracefreeNormLocal (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartTracefreeNormLocal b T g hsm x) =
      tracefreeRicciNormSq b g R t x := by
  change (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val
    (chartTracefreeNormLocal b T g hsm x) (flowChartPoint (I := I) T x ht) = _
  have he := congrFun (val_chartTracefreeNormLocal b T g c R hsm hcs htor hmet hR x)
    (flowChartPoint (I := I) T x ht)
  simpa only [LocAlg.resU_apply, flowChartPoint, extChartAt_to_inv] using he

include hcs htor hmet hR in
lemma eval_chartGradientNormLocal (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht) (chartGradientNormLocal b T g hsm x) =
      tracefreeRicciGradientNormSq b g c R t x := by
  change (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val
    (chartGradientNormLocal b T g hsm x) (flowChartPoint (I := I) T x ht) = _
  have he := congrFun (val_chartGradientNormLocal b T g c R hsm hcs htor hmet hR x)
    (flowChartPoint (I := I) T x ht)
  simpa only [LocAlg.resU_apply, flowChartPoint, extChartAt_to_inv] using he

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
