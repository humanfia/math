import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciGradientGeometry
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalTensorCalculus

/-! Smooth local algebra representing the tensors and norms of the actual flow. -/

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

/-- The open interior space-time chart used for differential-algebra identities. -/
noncomputable def flowChartOpen (x : M) : Set (ℝ × E) := Ioo 0 T ×ˢ (extChartAt I x).target

lemma flowChartOpen_isOpen (x : M) : IsOpen (flowChartOpen (I := I) T x) :=
  isOpen_Ioo.prod (isOpen_target x)

lemma flowChartOpen_subset (x : M) : flowChartOpen (I := I) T x ⊆ domT I T x :=
  fun _ hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩

/-- Spatial partial derivatives as derivations of this local algebra. -/
noncomputable def chartSpaceDer (x : M) (i : Fin n) :
    Derivation ℝ (LocAlg.smoothAlg (flowChartOpen (I := I) T x)) (LocAlg.smoothAlg (flowChartOpen (I := I) T x)) :=
  LocAlg.dDer (flowChartOpen_isOpen (I := I) T x) ((0 : ℝ), b i)

noncomputable def chartTimeDer (x : M) :
    Derivation ℝ (LocAlg.smoothAlg (flowChartOpen (I := I) T x)) (LocAlg.smoothAlg (flowChartOpen (I := I) T x)) :=
  LocAlg.dDer (flowChartOpen_isOpen (I := I) T x) ((1 : ℝ), (0 : E))

noncomputable def chartMetricLocal (x : M) : Fin n → Fin n → LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  LocAlg.gLoc (fun i j => (gco_contDiffOn_T b T g hsm x i j).mono (flowChartOpen_subset (I := I) T x))

noncomputable def chartInverseLocal (x : M) : Fin n → Fin n → LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  LocAlg.PLoc (fun i j => (gco_contDiffOn_T b T g hsm x i j).mono (flowChartOpen_subset (I := I) T x))
    (fun p hp => det_ne_zero_domT b T g x p (flowChartOpen_subset (I := I) T x hp))

noncomputable def chartGammaLocal (x : M) : Fin n → Fin n → Fin n → LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  christ (fun i => ⇑(chartSpaceDer (I := I) b T x i)) (chartMetricLocal b T g hsm x) (chartInverseLocal b T g hsm x)

noncomputable def chartRicciLocal (x : M) : Fin n → Fin n → LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  ricci (fun i => ⇑(chartSpaceDer (I := I) b T x i)) (chartMetricLocal b T g hsm x) (chartInverseLocal b T g hsm x)

noncomputable def chartScalarLocal (x : M) : LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  scal (fun i => ⇑(chartSpaceDer (I := I) b T x i)) (chartMetricLocal b T g hsm x) (chartInverseLocal b T g hsm x)

noncomputable def chartTracefreeLocal (x : M) : Fin n → Fin n → LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  tracefreeTwo (fun i => ⇑(chartSpaceDer (I := I) b T x i)) (chartMetricLocal b T g hsm x) (chartInverseLocal b T g hsm x)

lemma val_chartMetricLocal (x : M) (i j : Fin n) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartMetricLocal b T g hsm x i j) =
      LocAlg.resU (flowChartOpen (I := I) T x) (gco b g x i j) := rfl

lemma val_chartInverseLocal (x : M) (i j : Fin n) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartInverseLocal b T g hsm x i j) =
      LocAlg.resU (flowChartOpen (I := I) T x) (invMat (gco b g x) i j) := rfl

lemma val_chartGammaLocal (x : M) (k i j : Fin n) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartGammaLocal b T g hsm x k i j) =
      LocAlg.resU (flowChartOpen (I := I) T x) (christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) k i j) :=
  ScalarChart.val_christ_loc (flowChartOpen_isOpen (I := I) T x) (flowChartOpen_subset (I := I) T x) b _ _ k i j

lemma val_chartRicciLocal (x : M) (i j : Fin n) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartRicciLocal b T g hsm x i j) =
      LocAlg.resU (flowChartOpen (I := I) T x) (ricci (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j) :=
  LocAlg.val_ricci_loc (flowChartOpen_isOpen (I := I) T x) (flowChartOpen_subset (I := I) T x) _ _ b i j

lemma val_chartScalarLocal (x : M) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartScalarLocal b T g hsm x) =
      LocAlg.resU (flowChartOpen (I := I) T x) (scal (DcoT I b T x) (gco b g x) (invMat (gco b g x))) :=
  LocAlg.val_scal_loc (flowChartOpen_isOpen (I := I) T x) (flowChartOpen_subset (I := I) T x) _ _ b

lemma val_chartTracefreeLocal (x : M) (i j : Fin n) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartTracefreeLocal b T g hsm x i j) =
      LocAlg.resU (flowChartOpen (I := I) T x) (tracefreeRicciCoordinates b T g x i j) := by
  have he : tracefreeTwo (DcoT I b T x) (gco b g x) (invMat (gco b g x)) i j =
      tracefreeRicciCoordinates b T g x i j := by
    funext p
    simp only [tracefreeTwo, tracefreeRicciCoordinates, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]
    ring
  rw [← he]
  exact ScalarChart.val_tracefree_loc (flowChartOpen_isOpen (I := I) T x) (flowChartOpen_subset (I := I) T x) b _ _ i j

lemma val_chartTracefreeDerivativeLocal (x : M) (i j k : Fin n) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val
      (covDerivativeTwo (chartSpaceDer (I := I) b T x) (chartGammaLocal b T g hsm x) (chartTracefreeLocal b T g hsm x) i j k) =
      LocAlg.resU (flowChartOpen (I := I) T x) (tracefreeRicciGradientCoordinates b T g x i j k) :=
  ScalarChart.val_covDerivativeTwo_of_eq (flowChartOpen_isOpen (I := I) T x) (flowChartOpen_subset (I := I) T x) b
    _ _ _ _ (val_chartGammaLocal b T g hsm x) (val_chartTracefreeLocal b T g hsm x) i j k

/-- Local squared tracefree Ricci norm, as an element of the smooth algebra. -/
noncomputable def chartTracefreeNormLocal (x : M) : LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  tensorSquareNorm (chartInverseLocal b T g hsm x) (chartTracefreeLocal b T g hsm x)

/-- Local squared derivative norm, with the product metric on three covariant slots. -/
noncomputable def chartGradientNormLocal (x : M) : LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  bundlePair (prolongedMetric (chartInverseLocal b T g hsm x)
    (prolongedMetric (chartInverseLocal b T g hsm x) (chartInverseLocal b T g hsm x)))
    (fun v : Fin n × (Fin n × Fin n) => bundleD (chartSpaceDer (I := I) b T x)
      (covTwoConnection (chartGammaLocal b T g hsm x)) v.1 (Function.uncurry (chartTracefreeLocal b T g hsm x)) v.2)
    (fun v : Fin n × (Fin n × Fin n) => bundleD (chartSpaceDer (I := I) b T x)
      (covTwoConnection (chartGammaLocal b T g hsm x)) v.1 (Function.uncurry (chartTracefreeLocal b T g hsm x)) v.2)

include hcs htor hmet hR in
lemma val_chartTracefreeNormLocal (x : M) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartTracefreeNormLocal b T g hsm x) =
      LocAlg.resU (flowChartOpen (I := I) T x)
        (fun p : ℝ × E => tracefreeRicciNormSq b g R p.1 ((extChartAt I x).symm p.2)) := by
  have he := ScalarChart.val_tensorSquareNorm_of_eq (chartInverseLocal b T g hsm x)
    (chartTracefreeLocal b T g hsm x) (invMat (gco b g x)) (tracefreeRicciCoordinates b T g x)
    (val_chartInverseLocal b T g hsm x) (val_chartTracefreeLocal b T g hsm x)
  refine he.trans ?_
  ext p
  exact (tracefreeRicciNormSq_chart_eq b T g c R hsm hcs htor hmet hR x
    (flowChartOpen_subset (I := I) T x p.2)).symm

include hcs htor hmet hR in
lemma val_chartGradientNormLocal (x : M) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartGradientNormLocal b T g hsm x) =
      LocAlg.resU (flowChartOpen (I := I) T x)
        (fun p : ℝ × E => tracefreeRicciGradientNormSq b g c R p.1 ((extChartAt I x).symm p.2)) := by
  have he : (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartGradientNormLocal b T g hsm x) =
      LocAlg.resU (flowChartOpen (I := I) T x) (tracefreeRicciGradientNormCoordinates b T g x) := by
    apply ScalarChart.val_bundlePair_of_eq
    · intro i j
      simp only [prolongedMetric, map_mul, val_chartInverseLocal]
    · intro i
      rw [← covDerivativeTwo_eq]
      exact val_chartTracefreeDerivativeLocal b T g hsm x i.1 i.2.1 i.2.2
    · intro i
      rw [← covDerivativeTwo_eq]
      exact val_chartTracefreeDerivativeLocal b T g hsm x i.1 i.2.1 i.2.2
  refine he.trans ?_
  ext p
  exact (tracefreeRicciGradientNormSq_chart_eq b T g c R hsm hcs htor hmet hR x
    (flowChartOpen_subset (I := I) T x p.2)).symm

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
