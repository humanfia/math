import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciTensorGeometry
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateTensorDerivative
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorNormCoordinates

/-! Joint smoothness and coordinate formulas for the tracefree Ricci gradient. -/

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

/-- Coordinate tracefree Ricci on the half-open flow domain. -/
noncomputable def tracefreeRicciCoordinates (x : M) (i j : Fin n) : ℝ × E → ℝ :=
  fun p => ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j p -
    (1 / 3 : ℝ) * scal (DcoT I b T x) (gco b g x) (invMat (gco b g x)) p * gco b g x i j p

/-- Its first covariant derivative in coordinates. -/
noncomputable def tracefreeRicciGradientCoordinates (x : M) (i j k : Fin n) : ℝ × E → ℝ :=
  fun p => DcoT I b T x i (tracefreeRicciCoordinates b T g x j k) p -
    ∑ a, christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) a i j p *
      tracefreeRicciCoordinates b T g x a k p -
    ∑ a, christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) a i k p *
      tracefreeRicciCoordinates b T g x j a p

include hsm in
lemma tracefreeRicciCoordinates_contDiffOn (x : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (tracefreeRicciCoordinates b T g x i j) (domT I T x) :=
  (ricci_contDiffOn (uniqueDiffOn_domT T x) b (gco_contDiffOn_T b T g hsm x)
    (det_ne_zero_domT b T g x) i j).sub
      ((contDiffOn_const.mul (ScoT_contDiffOn b T g hsm x)).mul (gco_contDiffOn_T b T g hsm x i j))

include hsm in
lemma christ_T_contDiffOn (x : M) (k i j : Fin n) :
    ContDiffOn ℝ ∞ (christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) k i j)
      (domT I T x) := by
  have hD (i j k : Fin n) := pd_contDiffOn (uniqueDiffOn_domT T x)
    (gco_contDiffOn_T b T g hsm x j k) ((0 : ℝ), b i)
  have hP := invMat_contDiffOn (gco_contDiffOn_T b T g hsm x) (det_ne_zero_domT b T g x)
  have he : christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) k i j =
      (fun p => ∑ l, invMat (gco b g x) k l p * chrisK (DcoT I b T x) (gco b g x) i j l p) := by
    funext p
    simp only [christ, Finset.sum_apply, Pi.mul_apply]
  rw [he]
  apply ContDiffOn.sum
  intro l _
  apply (hP k l).mul
  exact (((hD i j l).add (hD j i l)).sub (hD l i j)).const_smul (1 / 2 : ℝ)

include hsm in
lemma tracefreeRicciGradientCoordinates_contDiffOn (x : M) (i j k : Fin n) :
    ContDiffOn ℝ ∞ (tracefreeRicciGradientCoordinates b T g x i j k) (domT I T x) := by
  have hA := tracefreeRicciCoordinates_contDiffOn b T g hsm x
  have hΓ := christ_T_contDiffOn b T g hsm x
  exact ((pd_contDiffOn (uniqueDiffOn_domT T x) (hA j k) ((0 : ℝ), b i)).sub
    (ContDiffOn.sum (fun a _ => (hΓ a i j).mul (hA a k)))).sub
      (ContDiffOn.sum (fun a _ => (hΓ a i k).mul (hA j a)))

include hsm in
lemma chartChristoffel_eq_christ_T (x : M) {p : ℝ × E} (hp : p ∈ domT I T x)
    (k i j : Fin n) :
    chartChristoffel b (g p.1) x k i j p.2 =
      christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) k i j p := by
  have hD (i j k : Fin n) : DcoT I b T x i (gco b g x j k) p =
      fderiv ℝ (fun z => coordMetric1 (g p.1) x z (b j) (b k)) p.2 (b i) :=
    pd_space_eq_D (isOpen_target x) hp.1 hp.2
      ((gco_contDiffOn_T b T g hsm x j k).differentiableOn (by simp) p hp) (b i)
  simp only [chartChristoffel, christ, Finset.sum_apply, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hD]

include hsm hcs htor hmet hR in
lemma tracefreeRicciGradientTensor_chart_basis (x : M) {p : ℝ × E} (hp : p ∈ domT I T x)
    (i j k : Fin n) :
    chartTensor (I := I) (tracefreeRicciGradientTensor b g c R p.1) x p.2 ![b i, b j, b k] =
      tracefreeRicciGradientCoordinates b T g x i j k p := by
  let q := (extChartAt I x).symm p.2
  have hq : q ∈ (chartAt H x).source := mem_source_of_mem_target (I := I) hp.2
  have he : extChartAt I x q = p.2 := (extChartAt I x).right_inv hp.2
  have hBc : ContDiffAt ℝ ∞ (chartBilinear (I := I) (tracefreeRicciBilinear b g R p.1) x) p.2 := by
    have hh := tracefreeRicciBilinear_chart_contDiffOn b T g c R hsm hcs htor hmet hR x
    have hm : ContDiffOn ℝ ∞ (fun z : E => (p.1, z)) (extChartAt I x).target :=
      contDiffOn_const.prodMk contDiffOn_id
    have hmaps : MapsTo (fun z : E => (p.1, z)) (extChartAt I x).target (domT I T x) :=
      fun z hz => ⟨hp.1, hz⟩
    have hh' := hh.comp hm hmaps
    exact hh'.contDiffAt ((isOpen_target x).mem_nhds hp.2)
  have hB := tracefreeRicciBilinear_mdifferentiableAt b T g c R hsm hcs htor hmet hR hp.1 q
  have hd := bilinearCovariantDerivative_chart b (g p.1)
    (slice_contMDiff g (Ico 0 T) hsm hp.1) (c p.1) (htor p.1 hp.1) (hmet p.1 hp.1)
    (tracefreeRicciBilinear b g R p.1) x q hq hB (he.symm ▸ hBc) i j k
  rw [he] at hd
  change bilinearCovariantDerivative (tracefreeRicciBilinear b g R p.1) (c p.1) q
    (frameMap I x q (b i)) (frameMap I x q (b j)) (frameMap I x q (b k)) = _
  rw [hd]
  have hcoeff (a l : Fin n) : (fun z => chartBilinear (I := I) (tracefreeRicciBilinear b g R p.1) x z (b a) (b l)) =ᶠ[𝓝 p.2]
      (fun z => tracefreeRicciCoordinates b T g x a l (p.1, z)) := by
    filter_upwards [(isOpen_target x).mem_nhds hp.2] with z hz
    exact tracefreeRicciBilinear_chart_basis b T g c R hsm hcs htor hmet hR x (p := (p.1, z)) ⟨hp.1, hz⟩ a l
  have hD := pd_space_eq_D (isOpen_target x) hp.1 hp.2
    ((tracefreeRicciCoordinates_contDiffOn b T g hsm x j k).differentiableOn (by simp) p hp) (b i)
  rw [(hcoeff j k).fderiv_eq, ← hD]
  simp only [tracefreeRicciGradientCoordinates, chartChristoffel_eq_christ_T b T g hsm x hp,
    (hcoeff _ _).self_of_nhds]
  rfl

include hsm hcs htor hmet hR in
lemma tracefreeRicciGradientNormSq_chart_contDiffOn (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => tracefreeRicciGradientNormSq b g c R p.1 ((extChartAt I x).symm p.2))
      (domT I T x) := by
  have hc (v : Fin 3 → Fin n) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartTensor (I := I) (tracefreeRicciGradientTensor b g c R p.1) x p.2
        (fun r => b (v r))) (domT I T x) := by
    have he : (fun r : Fin 3 => b (v r)) = ![b (v 0), b (v 1), b (v 2)] := by
      ext r; fin_cases r <;> rfl
    rw [he]
    apply (tracefreeRicciGradientCoordinates_contDiffOn b T g hsm x (v 0) (v 1) (v 2)).congr
    intro p hp
    exact tracefreeRicciGradientTensor_chart_basis b T g c R hsm hcs htor hmet hR x hp _ _ _
  have hp := TensorNorm.pair_contDiffOn_basis b
    (fun p : ℝ × E => bil (chartMetricForm (g p.1) x p.2))
    (fun i j => gco_contDiffOn_T b T g hsm x i j)
    (fun p hp => (chartMetricForm_gram_posDef b (g p.1) x hp.2).det_pos.ne') 3
    (fun p => chartTensor (I := I) (tracefreeRicciGradientTensor b g c R p.1) x p.2)
    (fun p => chartTensor (I := I) (tracefreeRicciGradientTensor b g c R p.1) x p.2) hc hc
  exact hp.congr fun p hp => tensorNormSq_chart b (g p.1) (tracefreeRicciGradientTensor b g c R p.1) x hp.2

include hsm hcs htor hmet hR in
lemma tracefreeRicciGradientNormSq_continuousOn :
    ContinuousOn (fun p : ℝ × M => tracefreeRicciGradientNormSq b g c R p.1 p.2) (Ico 0 T ×ˢ univ) :=
  scalar_continuousOn_of_chart (Ico 0 T) _ (fun x =>
    (tracefreeRicciGradientNormSq_chart_contDiffOn b T g c R hsm hcs htor hmet hR x).continuousOn)

/-- The squared norm of the coordinate tracefree Ricci form. -/
noncomputable def tracefreeRicciNormCoordinates (x : M) : ℝ × E → ℝ :=
  bundlePair (prolongedMetric (invMat (gco b g x)) (invMat (gco b g x)))
    (Function.uncurry (tracefreeRicciCoordinates b T g x))
    (Function.uncurry (tracefreeRicciCoordinates b T g x))

/-- The squared norm of the coordinate tracefree Ricci derivative. -/
noncomputable def tracefreeRicciGradientNormCoordinates (x : M) : ℝ × E → ℝ :=
  bundlePair (prolongedMetric (invMat (gco b g x))
    (prolongedMetric (invMat (gco b g x)) (invMat (gco b g x))))
    (fun v : Fin n × (Fin n × Fin n) => tracefreeRicciGradientCoordinates b T g x v.1 v.2.1 v.2.2)
    (fun v : Fin n × (Fin n × Fin n) => tracefreeRicciGradientCoordinates b T g x v.1 v.2.1 v.2.2)

include hsm hcs htor hmet hR in
lemma tracefreeRicciNormSq_chart_eq (x : M) {p : ℝ × E} (hp : p ∈ domT I T x) :
    tracefreeRicciNormSq b g R p.1 ((extChartAt I x).symm p.2) = tracefreeRicciNormCoordinates b T g x p := by
  have hA (a l : Fin n) :
      chartTensor (I := I) (tracefreeRicciTensor b g R p.1) x p.2 ![b a, b l] =
        tracefreeRicciCoordinates b T g x a l p :=
    tracefreeRicciBilinear_chart_basis b T g c R hsm hcs htor hmet hR x hp a l
  unfold tracefreeRicciNormSq
  rw [tensorNormSq_chart b (g p.1) (tracefreeRicciTensor b g R p.1) x hp.2,
    TensorNorm.pair_two_eq_bundlePair]
  simp only [tracefreeRicciNormCoordinates, bundlePair, prolongedMetric, Finset.sum_apply,
    Pi.mul_apply, hA]
  rfl

include hsm hcs htor hmet hR in
lemma tracefreeRicciGradientNormSq_chart_eq (x : M) {p : ℝ × E} (hp : p ∈ domT I T x) :
    tracefreeRicciGradientNormSq b g c R p.1 ((extChartAt I x).symm p.2) =
      tracefreeRicciGradientNormCoordinates b T g x p := by
  unfold tracefreeRicciGradientNormSq
  rw [tensorNormSq_chart b (g p.1) (tracefreeRicciGradientTensor b g c R p.1) x hp.2,
    TensorNorm.pair_three_eq_bundlePair]
  simp only [tracefreeRicciGradientNormCoordinates, bundlePair, prolongedMetric, Finset.sum_apply,
    Pi.mul_apply, tracefreeRicciGradientTensor_chart_basis b T g c R hsm hcs htor hmet hR x hp]
  rfl

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
