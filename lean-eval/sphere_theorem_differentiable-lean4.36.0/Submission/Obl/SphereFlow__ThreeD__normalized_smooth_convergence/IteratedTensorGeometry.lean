import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorFlowRegularity
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciGradientGeometry

/-! The intrinsic tower of iterated covariant derivatives of tracefree Ricci. -/

open Bundle Set Filter Function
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


/-- The k-th iterated derivative, with derivative slots preceding the Ricci slots. -/
noncomputable def iteratedTracefreeRicciTensor :
    (k : ℕ) → ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k+2) => TangentSpace I y) ℝ
  | 0 => fun t y => tracefreeRicciTensor (E := E) (I := I) b g R t y
  | k+1 => fun t => tensorCovariantDerivative (iteratedTracefreeRicciTensor k t) (c t)

/-- Its invariant squared norm. -/
noncomputable def iteratedTracefreeRicciNormSq (k : ℕ) (t : ℝ) (x : M) : ℝ :=
  tensorNormSq b (g t) (nativeTensorField (I := I) (iteratedTracefreeRicciTensor b g c R k t)) x

lemma iteratedTracefreeRicciNormSq_zero (t : ℝ) (x : M) :
    iteratedTracefreeRicciNormSq b g c R 0 t x = tracefreeRicciNormSq b g R t x := rfl

include hsm hcs htor hmet hR in
lemma iteratedTracefreeRicciTensor_chart_contDiffOn (k : ℕ) (x : M) (a : Fin (k+2) → Fin n) :
    ContDiffOn ℝ ∞ (tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x a)
      (domT I T x) := by
  induction k generalizing x with
  | zero =>
    have hh := ((tracefreeRicciBilinear_chart_contDiffOn b T g c R hsm hcs htor hmet hR x).clm_apply
      (contDiffOn_const (c := b (a 0)))).clm_apply (contDiffOn_const (c := b (a 1)))
    exact hh
  | succ k ih =>
    exact tensorTimeChart_covariantDerivative_contDiffOn b T g c hsm htor hmet
      (iteratedTracefreeRicciTensor b g c R k) (fun x a => ih x a) x a

include hsm hcs htor hmet hR in
lemma iteratedTracefreeRicciNormSq_chart_contDiffOn (k : ℕ) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      iteratedTracefreeRicciNormSq b g c R k p.1 ((extChartAt I x).symm p.2)) (domT I T x) :=
  tensorNormSq_timeChart_contDiffOn b T g hsm (iteratedTracefreeRicciTensor b g c R k)
    (iteratedTracefreeRicciTensor_chart_contDiffOn b T g c R hsm hcs htor hmet hR k) x

include hsm hcs htor hmet hR in
lemma iteratedTracefreeRicciNormSq_continuousOn (k : ℕ) :
    ContinuousOn (fun p : ℝ × M => iteratedTracefreeRicciNormSq b g c R k p.1 p.2)
      (Ico 0 T ×ˢ univ) :=
  tensorNormSq_time_continuousOn b T g hsm (iteratedTracefreeRicciTensor b g c R k)
    (iteratedTracefreeRicciTensor_chart_contDiffOn b T g c R hsm hcs htor hmet hR k)

lemma iteratedTracefreeRicciNormSq_nonneg (hn : Module.finrank ℝ E = n)
    (k : ℕ) (t : ℝ) (x : M) : 0 ≤ iteratedTracefreeRicciNormSq b g c R k t x :=
  tensorNormSq_nonneg hn b (g t) _ x

lemma iteratedTracefreeRicciTensor_eq_basis (b' : Module.Basis (Fin n) ℝ E) (k : ℕ) :
    iteratedTracefreeRicciTensor b g c R k = iteratedTracefreeRicciTensor b' g c R k := by
  induction k with
  | zero =>
    funext t
    simp only [iteratedTracefreeRicciTensor, tracefreeRicciTensor,
      tracefreeRicciBilinear_eq_basis b g R b' t]
    rfl
  | succ k ih =>
    simp only [iteratedTracefreeRicciTensor, ih]

lemma iteratedTracefreeRicciNormSq_eq_basis (b' : Module.Basis (Fin n) ℝ E)
    (k : ℕ) (t : ℝ) (x : M) :
    iteratedTracefreeRicciNormSq b g c R k t x = iteratedTracefreeRicciNormSq b' g c R k t x := by
  unfold iteratedTracefreeRicciNormSq
  rw [iteratedTracefreeRicciTensor_eq_basis b g c R b' k]
  apply TensorNorm.pair_eq_basis
  exact (gram_posDef b (bil (E := E) ((g t).inner x)) (fun u v => (g t).symm x u v)
    (fun v hv => (g t).pos x v hv)).det_pos.ne'

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
