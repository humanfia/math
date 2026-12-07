/- Generic regularity adapted from same-tree o084/x0245 f32046e90a3ff8a7d45f4e1f0b86209debe219ba, now on the entire nonnegative time axis. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.MultilinearCoordinateDerivative
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Flow

/-! Joint chart regularity is preserved by arbitrary covariant differentiation. -/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ici (0 : ℝ)) Set.univ))
  (hcs : ∀ t ∈ Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞))
  (htor : ∀ t ∈ Ici (0 : ℝ), (c t).torsion = 0)
  (hmet : ∀ t ∈ Ici (0 : ℝ), @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (g t)) (c t))
  (hR : ∀ t ∈ Ici (0 : ℝ), ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)


include hsm in
lemma christ_normalized_contDiffOn (x : M) (i j k : Fin n) :
    ContDiffOn ℝ ∞ (christ (Dco I b x) (gco b g x) (invMat (gco b g x)) i j k) (dom I x) := by
  have hG := gco_contDiffOn b g hsm x
  have hP := invMat_contDiffOn hG (det_ne_zero_dom b g x)
  have hK (a c e : Fin n) : ContDiffOn ℝ ∞ (chrisK (Dco I b x) (gco b g x) a c e) (dom I x) := by
    unfold chrisK
    exact (((pd_contDiffOn (uniqueDiffOn_dom x) (hG _ _) _).add
      (pd_contDiffOn (uniqueDiffOn_dom x) (hG _ _) _)).sub
      (pd_contDiffOn (uniqueDiffOn_dom x) (hG _ _) _)).const_smul (1/2 : ℝ)
  unfold christ
  have hh := ContDiffOn.sum (s := Finset.univ) (fun l _ => (hP i l).mul (hK j k l))
  convert hh using 1
  ext p
  simp only [Finset.sum_apply, Pi.mul_apply]

include hsm in
lemma chartChristoffel_eq_christ (x : M) {p : ℝ × E} (hp : p ∈ dom I x)
    (i j k : Fin n) :
    chartChristoffel b (g p.1) x i j k p.2 =
      christ (Dco I b x) (gco b g x) (invMat (gco b g x)) i j k p := by
  have hG := gco_contDiffOn b g hsm x
  have hD (a c e : Fin n) :
      fderiv ℝ (fun z => gco b g x c e (p.1,z)) p.2 (b a) =
        Dco I b x a (gco b g x c e) p :=
    (pd_space_eq (isOpen_target x) hp.1 hp.2
      ((hG c e).differentiableOn (by simp) p hp) (b a)).symm
  unfold chartChristoffel christ
  simp only [Finset.sum_apply, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  change (1/2 : ℝ) * (fderiv ℝ (fun z => gco b g x k l (p.1,z)) p.2 (b j) +
      fderiv ℝ (fun z => gco b g x j l (p.1,z)) p.2 (b k) -
      fderiv ℝ (fun z => gco b g x j k (p.1,z)) p.2 (b l)) = _
  rw [hD, hD, hD]
  rfl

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
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (dom I x))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : M) : TensorMDifferentiableAt (I := I) (A t) x := by
  apply tensorMDifferentiableAt_of_chart b
  intro a
  have hc : ContDiffOn ℝ ∞ (fun z => tensorTimeChart b A x a (t,z)) (extChartAt I x).target := by
    have hm : ContDiffOn ℝ ∞ (fun z : E => (t,z)) (extChartAt I x).target :=
      contDiffOn_const.prodMk contDiffOn_id
    have hmaps : MapsTo (fun z : E => (t,z)) (extChartAt I x).target (dom I x) :=
      fun z hz => ⟨ht,hz⟩
    have hh := (hA x a).comp hm hmaps
    exact hh
  exact (hc.contDiffAt ((isOpen_target x).mem_nhds (mem_extChartAt_target x))).differentiableAt (by simp)

include hsm htor hmet in
lemma tensorTimeChart_covariantDerivative {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (dom I x))
    (x : M) {p : ℝ × E} (hp : p ∈ dom I x) (a : Fin (k+1) → Fin n) :
    tensorTimeChart b (fun t => tensorCovariantDerivative (A t) (c t)) x a p =
      Dco I b x (a 0) (tensorTimeChart b A x (fun l : Fin k => a l.succ)) p -
      ∑ l : Fin k, ∑ j, christ (Dco I b x) (gco b g x) (invMat (gco b g x)) j (a 0) (a l.succ) p *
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
        (fun z hz => (⟨hp.1,hz⟩ : (p.1,z) ∈ dom I x))
      exact hh
    exact (hs.contDiffAt ((isOpen_target x).mem_nhds hp.2)).differentiableAt (by simp)
  have hh := tensorCovariantDerivative_chart b (g p.1) (slice_contMDiff g (Ici (0 : ℝ)) hsm hp.1)
    (c p.1) (htor p.1 hp.1) (hmet p.1 hp.1) (A p.1) x q hq
    (tensorMDifferentiableAt_of_timeChart b A hA hp.1 q) hAc (a 0) (fun l : Fin k => a l.succ)
  rw [hqp] at hh
  have hD := pd_space_eq (isOpen_target (I := I) x) hp.1 hp.2
    ((hA x (fun l : Fin k => a l.succ)).differentiableOn (by simp) p hp) (b (a 0))
  have he : (fun r : Fin (k+1) => frameMap I x q (b (a r))) =
      Fin.cons (frameMap I x q (b (a 0))) (fun l => frameMap I x q (b (a l.succ))) := by
    funext r
    refine Fin.cases ?_ (fun l => ?_) r <;> rfl
  rw [tensorTimeChart_apply, show (extChartAt I x).symm p.2 = q from rfl, he, hh]
  change Dco I b x (a 0) (tensorTimeChart b A x (fun l : Fin k => a l.succ)) p = _ at hD
  rw [hD]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  rw [chartChristoffel_eq_christ b g hsm x hp]
  rfl

include hsm htor hmet in
lemma tensorTimeChart_covariantDerivative_contDiffOn {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (dom I x))
    (x : M) (a : Fin (k+1) → Fin n) :
    ContDiffOn ℝ ∞ (tensorTimeChart b (fun t => tensorCovariantDerivative (A t) (c t)) x a)
      (dom I x) := by
  have hh : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      Dco I b x (a 0) (tensorTimeChart b A x (fun l : Fin k => a l.succ)) p -
      ∑ l : Fin k, ∑ j, christ (Dco I b x) (gco b g x) (invMat (gco b g x)) j (a 0) (a l.succ) p *
        tensorTimeChart b A x (update (fun l : Fin k => a l.succ) l j) p) (dom I x) :=
    (pd_contDiffOn (uniqueDiffOn_dom x) (hA x _) _).sub
      (ContDiffOn.sum fun l _ => ContDiffOn.sum fun j _ =>
        (christ_normalized_contDiffOn b g hsm x j (a 0) (a l.succ)).mul (hA x _))
  apply hh.congr
  intro p hp
  exact tensorTimeChart_covariantDerivative b g c hsm htor hmet A hA x hp a


include hsm in
lemma tensorNormSq_timeChart_contDiffOn {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (dom I x)) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      tensorNormSq b (g p.1) (nativeTensorField (I := I) (A p.1)) ((extChartAt I x).symm p.2))
      (dom I x) := by
  have hA' (v : Fin k → E) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E =>
        chartTensor (I := I) (nativeTensorField (I := I) (A p.1)) x p.2 v) (dom I x) := by
    have hh : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
        ∑ a : Fin k → Fin n, (∏ i, b.repr (v i) (a i))*tensorTimeChart b A x a p) (dom I x) :=
      ContDiffOn.sum fun a _ => contDiffOn_const.mul (hA x a)
    apply hh.congr
    intro p hp
    exact multilinear_basis_expansion b _ v
  exact tensorNormSq_chart_contDiffOn b (Ici (0 : ℝ)) g hsm
    (fun t => nativeTensorField (I := I) (A t)) x hA'


include hsm in
lemma tensorNormSq_time_continuousOn {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (hA : ∀ x a, ContDiffOn ℝ ∞ (tensorTimeChart b A x a) (dom I x)) :
    ContinuousOn (fun p : ℝ × M =>
      tensorNormSq b (g p.1) (nativeTensorField (I := I) (A p.1)) p.2) (Ici (0 : ℝ) ×ˢ univ) :=
  scalar_continuousOn_of_chart (I := I) (Ici (0 : ℝ))
    (fun t y => tensorNormSq b (g t) (nativeTensorField (I := I) (A t)) y) (fun x =>
    (tensorNormSq_timeChart_contDiffOn b g hsm A hA x).continuousOn)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
