import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedTensorGeometry
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetTensorIndices
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartAlgebra
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciGradientGeometry

/-! The intrinsic derivative tower is represented by the recursive coordinate jet algebra. -/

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



noncomputable def chartIteratedTracefreeLocal (x : M) (k : ℕ) :
    JetIndex (Fin n) (Fin n × Fin n) k → LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  jetSection (chartSpaceDer (I := I) b T x) (covTwoConnection (chartGammaLocal b T g hsm x))
    (chartGammaLocal b T g hsm x) (Function.uncurry (chartTracefreeLocal b T g hsm x)) k

noncomputable def chartIteratedNormLocal (x : M) (k : ℕ) :
    LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  jetSquare (chartSpaceDer (I := I) b T x) (covTwoConnection (chartGammaLocal b T g hsm x))
    (chartGammaLocal b T g hsm x) (chartInverseLocal b T g hsm x)
    (prolongedMetric (chartInverseLocal b T g hsm x) (chartInverseLocal b T g hsm x))
    (Function.uncurry (chartTracefreeLocal b T g hsm x)) k

include hcs htor hmet hR in
lemma val_chartIteratedTracefreeLocal (x : M) (k : ℕ) (a : JetIndex (Fin n) (Fin n × Fin n) k) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartIteratedTracefreeLocal b T g hsm x k a) =
      LocAlg.resU (flowChartOpen (I := I) T x)
        (tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x (jetTensorTuple k a)) := by
  classical
  induction k with
  | zero =>
    change (LocAlg.smoothAlg _).val (chartTracefreeLocal b T g hsm x a.1 a.2) = _
    rw [val_chartTracefreeLocal]
    funext q
    exact (tracefreeRicciBilinear_chart_basis b T g c R hsm hcs htor hmet hR x
      (flowChartOpen_subset (I := I) T x q.2) a.1 a.2).symm
  | succ k ih =>
    rcases a with ⟨i,a⟩
    let u := chartIteratedTracefreeLocal b T g hsm x k
    let Γ := chartGammaLocal b T g hsm x
    let Γf := christ (DcoT I b T x) (gco b g x) (invMat (gco b g x))
    have hd := ScalarChart.val_derivative_of_eq (flowChartOpen_isOpen (I := I) T x)
      (flowChartOpen_subset (I := I) T x) (u a)
      (tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x (jetTensorTuple k a))
      (ih a) ((0:ℝ),b i)
    funext q
    let φ := ScalarChart.evalAt _ q
    have hΓ : (fun i j l => φ (Γ i j l)) = (fun i j l => Γf i j l q.val) := by
      funext i j l
      exact congrFun (val_chartGammaLocal b T g hsm x i j l) q
    have hu (p : JetIndex (Fin n) (Fin n × Fin n) k) :
        φ (u p) = tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x (jetTensorTuple k p) q :=
      congrFun (ih p) q
    have hc (p : JetIndex (Fin n) (Fin n × Fin n) k) :
        φ (jetConnection (covTwoConnection Γ) Γ k i a p) =
          jetConnection (covTwoConnection (fun i j l => Γf i j l q.val))
            (fun i j l => Γf i j l q.val) k i a p := by
      have hh := jetConnection_covTwo_map φ.toRingHom Γ k i a p
      change φ (jetConnection (covTwoConnection Γ) Γ k i a p) =
        jetConnection (covTwoConnection (fun i j l => φ (Γ i j l)))
          (fun i j l => φ (Γ i j l)) k i a p at hh
      rw [hΓ] at hh
      exact hh
    change φ (bundleD (chartSpaceDer (I := I) b T x)
      (jetConnection (covTwoConnection Γ) Γ k) i u a) = _
    simp only [bundleD, map_add, map_sum, map_mul, hc, hu]
    have hdq := congrFun hd q
    change φ (chartSpaceDer (I := I) b T x i (u a)) =
      DcoT I b T x i (tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x
        (jetTensorTuple k a)) q.val at hdq
    rw [hdq, jetConnection_action_tensor (fun i j l => Γf i j l q.val) k i a
      (fun v => tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x v q.val)]
    have ht := tensorTimeChart_covariantDerivative b T g c hsm htor hmet
      (iteratedTracefreeRicciTensor b g c R k)
      (iteratedTracefreeRicciTensor_chart_contDiffOn b T g c R hsm hcs htor hmet hR k)
      x (flowChartOpen_subset (I := I) T x q.2) (jetTensorTuple (k+1) (i,a))
    simpa only [iteratedTracefreeRicciTensor, LocAlg.resU_apply, Γf,
      jetTensorTuple, Fin.cons_zero, Fin.cons_succ, sub_eq_add_neg] using ht.symm


include hcs htor hmet hR in
lemma val_chartIteratedNormLocal (x : M) (k : ℕ) :
    (LocAlg.smoothAlg (flowChartOpen (I := I) T x)).val (chartIteratedNormLocal b T g hsm x k) =
      LocAlg.resU (flowChartOpen (I := I) T x)
        (fun p : ℝ × E => iteratedTracefreeRicciNormSq b g c R k p.1 ((extChartAt I x).symm p.2)) := by
  classical
  funext q
  let φ := ScalarChart.evalAt _ q
  let P := chartInverseLocal b T g hsm x
  let Pf : Fin n → Fin n → ℝ := fun i j => (invMat (gco b g x)) i j q.val
  have hP (i j : Fin n) : φ (P i j) = Pf i j :=
    congrFun (val_chartInverseLocal b T g hsm x i j) q
  have hG (i j : JetIndex (Fin n) (Fin n × Fin n) k) :
      φ (jetMetric P (prolongedMetric P P) k i j) = jetMetric Pf (prolongedMetric Pf Pf) k i j := by
    have hh := jetMetric_map φ.toRingHom P (prolongedMetric P P) k i j
    change φ (jetMetric P (prolongedMetric P P) k i j) =
      jetMetric (fun i j => φ (P i j)) (fun i j => φ (prolongedMetric P P i j)) k i j at hh
    simp only [prolongedMetric, map_mul, hP] at hh
    convert hh using 1 <;> rfl
  have hA (i : JetIndex (Fin n) (Fin n × Fin n) k) :
      φ (chartIteratedTracefreeLocal b T g hsm x k i) =
        tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x (jetTensorTuple k i) q.val :=
    congrFun (val_chartIteratedTracefreeLocal b T g c R hsm hcs htor hmet hR x k i) q
  change φ (bundlePair (jetMetric P (prolongedMetric P P) k)
    (chartIteratedTracefreeLocal b T g hsm x k) (chartIteratedTracefreeLocal b T g hsm x k)) = _
  have hn := tensorNormSq_chart b (g q.val.1)
    (nativeTensorField (I := I) (iteratedTracefreeRicciTensor b g c R k q.val.1)) x q.2.2
  change _ = iteratedTracefreeRicciNormSq b g c R k q.val.1 ((extChartAt I x).symm q.val.2)
  unfold iteratedTracefreeRicciNormSq
  rw [hn, tensor_pair_eq_jetMetric]
  simp only [bundlePair, map_sum, map_mul, hG, hA]
  rfl

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
