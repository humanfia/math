import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BilinearTensorGeometry
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BilinearCovariantDerivative
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarIco

/-! Intrinsic tracefree Ricci tensors and their smooth coordinate realizations. -/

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

/-- The tracefree Ricci form in dimension three. -/
noncomputable def tracefreeRicciBilinear (t : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  ricBil (R t) x - ((1 / 3 : ℝ) * Sint b g R t x) • bil (E := E) ((g t).inner x)

lemma tracefreeRicciBilinear_apply (t : ℝ) (x : M) (u v : TangentSpace I x) :
    tracefreeRicciBilinear b g R t x u v =
      ricInt (R t) x u v - (1 / 3 : ℝ) * Sint b g R t x * (g t).inner x u v := rfl

/-- The same bilinear form as a covariant tensor. -/
noncomputable def tracefreeRicciTensor (t : ℝ) (x : M) : TensorNorm.Covariant (E := E) 2 :=
  TensorNorm.ofBilinear (tracefreeRicciBilinear b g R t x)

/-- The intrinsic covariant derivative of tracefree Ricci. -/
noncomputable def tracefreeRicciGradientTensor (t : ℝ) (x : M) : TensorNorm.Covariant (E := E) 3 :=
  TensorNorm.ofTrilinear (bilinearCovariantDerivative (tracefreeRicciBilinear b g R t) (c t) x)

/-- The squared norm of tracefree Ricci, defined without choosing local frames. -/
noncomputable def tracefreeRicciNormSq (t : ℝ) (x : M) : ℝ :=
  tensorNormSq b (g t) (tracefreeRicciTensor b g R t) x

/-- The squared norm of its first covariant derivative. -/
noncomputable def tracefreeRicciGradientNormSq (t : ℝ) (x : M) : ℝ :=
  tensorNormSq b (g t) (tracefreeRicciGradientTensor b g c R t) x

include hsm hcs htor hmet hR in
lemma tracefreeRicciBilinear_chart_basis (x : M) {p : ℝ × E} (hp : p ∈ domT I T x)
    (i j : Fin n) :
    chartBilinear (I := I) (tracefreeRicciBilinear b g R p.1) x p.2 (b i) (b j) =
      ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j p -
        (1 / 3 : ℝ) * scal (DcoT I b T x) (gco b g x) (invMat (gco b g x)) p * gco b g x i j p := by
  have hq := mem_source_of_mem_target (I := I) hp.2
  rw [chartBilinear_apply, tracefreeRicciBilinear_apply,
    ricInt_frame_T b T g c R hsm hcs htor hmet hR x hp.1 hq,
    Sint_eq_T b T g c R hsm hcs htor hmet hR x hp.1 hq,
    (extChartAt I x).right_inv hp.2]
  rfl

include hsm hcs htor hmet hR in
lemma tracefreeRicciBilinear_chart_contDiffOn (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartBilinear (I := I) (tracefreeRicciBilinear b g R p.1) x p.2)
      (domT I T x) := by
  apply bilinear_contDiffOn_of_basis b
  intro i j
  have hr := ricci_contDiffOn (uniqueDiffOn_domT T x) b (gco_contDiffOn_T b T g hsm x)
    (det_ne_zero_domT b T g x) i j
  have hs := ScoT_contDiffOn b T g hsm x
  have hg := gco_contDiffOn_T b T g hsm x i j
  apply (hr.sub ((contDiffOn_const.mul hs).mul hg)).congr
  intro p hp
  exact tracefreeRicciBilinear_chart_basis b T g c R hsm hcs htor hmet hR x hp i j

include hsm hcs htor hmet hR in
lemma tracefreeRicciBilinear_mdifferentiableAt {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
    BilinearMDifferentiableAt (I := I) (tracefreeRicciBilinear b g R t) x := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hs : ContDiffOn ℝ ∞ (chartBilinear (I := I) (tracefreeRicciBilinear b g R t) x)
      (extChartAt I x).target := by
    apply bilinear_contDiffOn_of_basis b
    intro i j
    have hh := ((tracefreeRicciBilinear_chart_contDiffOn b T g c R hsm hcs htor hmet hR x).clm_apply
      (contDiffOn_const (c := b i))).clm_apply (contDiffOn_const (c := b j))
    have hm : ContDiffOn ℝ ∞ (fun z : E => (t, z)) (extChartAt I x).target :=
      contDiffOn_const.prodMk contDiffOn_id
    have hmaps : MapsTo (fun z : E => (t, z)) (extChartAt I x).target (domT I T x) :=
      fun z hz => ⟨ht, hz⟩
    have hcomp := hh.comp hm hmaps
    exact hcomp
  intro Y Z hY hZ
  exact pairing_mdifferentiableAt_of_chartBilinear (I := I) (tracefreeRicciBilinear b g R t) x
    (hs.contDiffAt ((isOpen_target x).mem_nhds (mem_extChartAt_target x))) Y Z hY hZ

include hsm hcs htor hmet hR in
lemma tracefreeRicciNormSq_chart_contDiffOn (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => tracefreeRicciNormSq b g R p.1 ((extChartAt I x).symm p.2))
      (domT I T x) := by
  apply tensorNormSq_chart_contDiffOn b (Ico 0 T) g hsm
  intro v
  have hc := tracefreeRicciBilinear_chart_contDiffOn b T g c R hsm hcs htor hmet hR x
  exact (hc.clm_apply contDiffOn_const).clm_apply contDiffOn_const

include hsm hcs htor hmet hR in
lemma tracefreeRicciNormSq_continuousOn :
    ContinuousOn (fun p : ℝ × M => tracefreeRicciNormSq b g R p.1 p.2) (Ico 0 T ×ˢ univ) :=
  scalar_continuousOn_of_chart (Ico 0 T) _ (fun x =>
    (tracefreeRicciNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR x).continuousOn)

lemma tracefreeRicciNormSq_nonneg (hn : Module.finrank ℝ E = n) (t : ℝ) (x : M) :
    0 ≤ tracefreeRicciNormSq b g R t x :=
  tensorNormSq_nonneg hn b (g t) _ x

lemma tracefreeRicciGradientNormSq_nonneg (hn : Module.finrank ℝ E = n) (t : ℝ) (x : M) :
    0 ≤ tracefreeRicciGradientNormSq b g c R t x :=
  tensorNormSq_nonneg hn b (g t) _ x

/-- The scalar curvature and hence the intrinsic tracefree tensor do not depend
on the basis used to perform the trace. -/
lemma Sint_eq_basis (b' : Module.Basis (Fin n) ℝ E) (t : ℝ) (x : M) :
    Sint b g R t x = Sint b' g R t x :=
  traceForm_eq_basis b b' (bil (E := E) ((g t).inner x)) (ricBil (R t) x)
    ((gram_posDef b (bil (E := E) ((g t).inner x)) (fun u v => (g t).symm x u v)
      (fun v hv => (g t).pos x v hv)).det_pos.ne')

lemma tracefreeRicciBilinear_eq_basis (b' : Module.Basis (Fin n) ℝ E) (t : ℝ) :
    tracefreeRicciBilinear b g R t = tracefreeRicciBilinear b' g R t := by
  funext x
  simp only [tracefreeRicciBilinear, Sint_eq_basis b g R b' t x]
  rfl

lemma tracefreeRicciNormSq_eq_basis (b' : Module.Basis (Fin n) ℝ E) (t : ℝ) (x : M) :
    tracefreeRicciNormSq b g R t x = tracefreeRicciNormSq b' g R t x := by
  unfold tracefreeRicciNormSq tracefreeRicciTensor
  rw [tracefreeRicciBilinear_eq_basis b g R b' t]
  apply TensorNorm.pair_eq_basis
  exact (gram_posDef b (bil (E := E) ((g t).inner x)) (fun u v => (g t).symm x u v)
    (fun v hv => (g t).pos x v hv)).det_pos.ne'

lemma tracefreeRicciGradientNormSq_eq_basis (b' : Module.Basis (Fin n) ℝ E) (t : ℝ) (x : M) :
    tracefreeRicciGradientNormSq b g c R t x = tracefreeRicciGradientNormSq b' g c R t x := by
  unfold tracefreeRicciGradientNormSq tracefreeRicciGradientTensor
  rw [tracefreeRicciBilinear_eq_basis b g R b' t]
  apply TensorNorm.pair_eq_basis
  exact (gram_posDef b (bil (E := E) ((g t).inner x)) (fun u v => (g t).symm x u v)
    (fun v hv => (g t).pos x v hv)).det_pos.ne'

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
