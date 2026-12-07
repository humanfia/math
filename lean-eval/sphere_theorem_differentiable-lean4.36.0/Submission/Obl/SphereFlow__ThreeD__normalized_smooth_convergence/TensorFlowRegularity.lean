import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MultilinearCoordinateDerivative
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciGradientGeometry

/-! Joint chart regularity is preserved by arbitrary covariant differentiation. -/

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

/-- A fixed-basis component of a time-dependent covariant tensor in a chart. -/
noncomputable def tensorTimeChart {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (x : M) (a : Fin k → Fin n) (p : ℝ × E) : ℝ :=
  chartTensor (I := I) (nativeTensorField (I := I) (A p.1)) x p.2 (fun i => b (a i))

lemma tensorTimeChart_apply {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (x : M) (a : Fin k → Fin n) (p : ℝ × E) :
    tensorTimeChart b A x a p = A p.1 ((extChartAt I x).symm p.2)
      (fun i => frameMap I x ((extChartAt I x).symm p.2) (b (a i))) := rfl

lemma tensorMDifferentiableAt_of_timeChart {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (domT I T x))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) : TensorMDifferentiableAt (I := I) (A t) x := by
  apply tensorMDifferentiableAt_of_chart b
  intro a
  have hc : ContDiffOn ℝ ∞ (fun z => tensorTimeChart b A x a (t,z)) (extChartAt I x).target := by
    have hm : ContDiffOn ℝ ∞ (fun z : E => (t,z)) (extChartAt I x).target :=
      contDiffOn_const.prodMk contDiffOn_id
    have hmaps : MapsTo (fun z : E => (t,z)) (extChartAt I x).target (domT I T x) :=
      fun z hz => ⟨ht,hz⟩
    have hh := (hA x a).comp hm hmaps
    exact hh
  exact (hc.contDiffAt ((isOpen_target x).mem_nhds (mem_extChartAt_target x))).differentiableAt (by simp)

include hsm htor hmet in
lemma tensorTimeChart_covariantDerivative {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (domT I T x))
    (x : M) {p : ℝ × E} (hp : p ∈ domT I T x) (a : Fin (k+1) → Fin n) :
    tensorTimeChart b (fun t => tensorCovariantDerivative (A t) (c t)) x a p =
      DcoT I b T x (a 0) (tensorTimeChart b A x (fun l : Fin k => a l.succ)) p -
      ∑ l : Fin k, ∑ j, christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) j (a 0) (a l.succ) p *
        tensorTimeChart b A x (update (fun l : Fin k => a l.succ) l j) p := by
  classical
  let q := (extChartAt I x).symm p.2
  have hq : q ∈ (chartAt H x).source := mem_source_of_mem_target hp.2
  have hqp : extChartAt I x q = p.2 := (extChartAt I x).right_inv hp.2
  have hAc (v : Fin k → Fin n) : DifferentiableAt ℝ
      (fun z => chartTensor (I := I) (nativeTensorField (I := I) (A p.1)) x z (fun l => b (v l)))
      (extChartAt I x q) := by
    rw [hqp]
    have hs : ContDiffOn ℝ ∞ (fun z => tensorTimeChart b A x v (p.1,z)) (extChartAt I x).target := by
      have hh := (hA x v).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz => (⟨hp.1,hz⟩ : (p.1,z) ∈ domT I T x))
      exact hh
    exact (hs.contDiffAt ((isOpen_target x).mem_nhds hp.2)).differentiableAt (by simp)
  have hh := tensorCovariantDerivative_chart b (g p.1) (slice_contMDiff g (Ico 0 T) hsm hp.1)
    (c p.1) (htor p.1 hp.1) (hmet p.1 hp.1) (A p.1) x q hq
    (tensorMDifferentiableAt_of_timeChart b T A hA hp.1 q) hAc (a 0) (fun l : Fin k => a l.succ)
  rw [hqp] at hh
  have hD := pd_space_eq_D (D := Ico 0 T) (isOpen_target (I := I) x) hp.1 hp.2
    ((hA x (fun l : Fin k => a l.succ)).differentiableOn (by simp) p hp) (b (a 0))
  have he : (fun r : Fin (k+1) => frameMap I x q (b (a r))) =
      Fin.cons (frameMap I x q (b (a 0))) (fun l => frameMap I x q (b (a l.succ))) := by
    funext r
    refine Fin.cases ?_ (fun l => ?_) r <;> rfl
  rw [tensorTimeChart_apply, show (extChartAt I x).symm p.2 = q from rfl, he, hh]
  change DcoT I b T x (a 0) (tensorTimeChart b A x (fun l : Fin k => a l.succ)) p = _ at hD
  rw [hD]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  rw [chartChristoffel_eq_christ_T b T g hsm x hp]
  rfl

include hsm htor hmet in
lemma tensorTimeChart_covariantDerivative_contDiffOn {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (domT I T x))
    (x : M) (a : Fin (k+1) → Fin n) :
    ContDiffOn ℝ ∞ (tensorTimeChart b (fun t => tensorCovariantDerivative (A t) (c t)) x a)
      (domT I T x) := by
  have hh : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      DcoT I b T x (a 0) (tensorTimeChart b A x (fun l : Fin k => a l.succ)) p -
      ∑ l : Fin k, ∑ j, christ (DcoT I b T x) (gco b g x) (invMat (gco b g x)) j (a 0) (a l.succ) p *
        tensorTimeChart b A x (update (fun l : Fin k => a l.succ) l j) p) (domT I T x) :=
    (pd_contDiffOn (uniqueDiffOn_domT T x) (hA x _) _).sub
      (ContDiffOn.sum fun l _ => ContDiffOn.sum fun j _ =>
        (christ_T_contDiffOn b T g hsm x j (a 0) (a l.succ)).mul (hA x _))
  apply hh.congr
  intro p hp
  exact tensorTimeChart_covariantDerivative b T g c hsm htor hmet A hA x hp a


include hsm in
lemma tensorNormSq_timeChart_contDiffOn {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (domT I T x)) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      tensorNormSq b (g p.1) (nativeTensorField (I := I) (A p.1)) ((extChartAt I x).symm p.2))
      (domT I T x) := by
  have hp := TensorNorm.pair_contDiffOn_basis b
    (fun p : ℝ × E => bil (chartMetricForm (g p.1) x p.2))
    (fun i j => coordMetric_contDiffOn g (Ico 0 T) hsm x (b i) (b j))
    (fun p hp => (chartMetricForm_gram_posDef b (g p.1) x hp.2).det_pos.ne') k
    (fun p => chartTensor (I := I) (nativeTensorField (I := I) (A p.1)) x p.2)
    (fun p => chartTensor (I := I) (nativeTensorField (I := I) (A p.1)) x p.2)
    (hA x) (hA x)
  exact hp.congr fun p hp => tensorNormSq_chart b (g p.1) _ x hp.2

include hsm in
lemma tensorNormSq_time_continuousOn {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (domT I T x)) :
    ContinuousOn (fun p : ℝ × M =>
      tensorNormSq b (g p.1) (nativeTensorField (I := I) (A p.1)) p.2) (Ico 0 T ×ˢ univ) :=
  scalar_continuousOn_of_chart (I := I) (Ico 0 T)
    (fun t y => tensorNormSq b (g t) (nativeTensorField (I := I) (A t)) y) (fun x =>
    (tensorNormSq_timeChart_contDiffOn b T g hsm A hA x).continuousOn)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
