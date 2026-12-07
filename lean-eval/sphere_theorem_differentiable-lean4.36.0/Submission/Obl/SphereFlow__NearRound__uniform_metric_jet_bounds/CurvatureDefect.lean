import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.RoundAlgebra
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureChart
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Geometry

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi Shi.Intr LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

/-- The full curvature defect from sectional curvature `κ`. -/
noncomputable def curvatureDefect (κ t : ℝ) (x : M) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => TangentSpace I x) ℝ := by
  change MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => E) ℝ
  exact @Sub.sub (MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => E) ℝ) _
    (curvatureJet (g := g) (D := D) (R := R) 0 t x)
    (κ • roundMultilinear (bil (E := E) ((g t).inner x)))

noncomputable def curvatureDefectEnergy (κ t : ℝ) (x : M) : ℝ :=
  tensorNormSq b (g t)
    (nativeTensorField (I := I) (curvatureDefect (g := g) (D := D) (R := R) κ t)) x

lemma curvatureDefectEnergy_nonneg (κ t : ℝ) (x : M) :
    0 ≤ curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x :=
  tensorNormSq_nonneg (by simpa using Module.finrank_eq_card_basis b) b (g t) _ x

lemma curvatureDefectEnergy_eq_basis (e : Module.Basis (Fin n) ℝ E) (κ t : ℝ) (x : M) :
    curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x =
      curvatureDefectEnergy e (g := g) (D := D) (R := R) κ t x := by
  apply TensorNorm.pair_eq_basis
  exact (gram_posDef b (bil (E := E) ((g t).inner x))
    (fun v w => (g t).symm x v w) (fun v hv => (g t).pos x v hv)).det_pos.ne'

lemma metric_sqrt_inner (G : RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) (v w : TangentSpace I x) :
    |G.inner x v w| ≤ Real.sqrt (G.inner x v v)*Real.sqrt (G.inner x w w) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨G⟩
  change |inner ℝ v w| ≤ Real.sqrt (inner ℝ v v)*Real.sqrt (inner ℝ w w)
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    abs_real_inner_le_norm v w

lemma roundMultilinear_metric_bound (G : RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) (v : Fin 4 → TangentSpace I x) :
    |roundMultilinear (bil (E := E) (G.inner x)) v| ≤
      2*∏ i, Real.sqrt (G.inner x (v i) (v i)) := by
  have h₁ := mul_le_mul (metric_sqrt_inner G x (v 1) (v 2))
    (metric_sqrt_inner G x (v 0) (v 3)) (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h₂ := mul_le_mul (metric_sqrt_inner G x (v 0) (v 2))
    (metric_sqrt_inner G x (v 1) (v 3)) (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h := abs_sub (G.inner x (v 1) (v 2)*G.inner x (v 0) (v 3))
    (G.inner x (v 0) (v 2)*G.inner x (v 1) (v 3))
  rw [abs_mul,abs_mul] at h
  change |G.inner x (v 1) (v 2)*G.inner x (v 0) (v 3)-
    G.inner x (v 0) (v 2)*G.inner x (v 1) (v 3)| ≤ _
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.isValue, Fin.reduceSucc]
  nlinarith

variable (hF : NormalizedFlow g D R ρ)

include hF in
lemma curvatureDefect_chart (κ : ℝ) (x : M) {p : ℝ × E} (hp : p ∈ dom I x)
    (a : Fin 4 → Fin n) :
    tensorTimeChart b (curvatureDefect (g := g) (D := D) (R := R) κ) x a p =
      tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) 0) x a p -
        κ*(gco b g x (a 1) (a 2) p*gco b g x (a 0) (a 3) p-
          gco b g x (a 0) (a 2) p*gco b g x (a 1) (a 3) p) := by
  let q := (extChartAt I x).symm p.2
  have hq : q ∈ (chartAt H x).source := mem_source_of_mem_target hp.2
  have he : extChartAt I x q = p.2 := (extChartAt I x).right_inv hp.2
  have hgij (i j : Fin n) :
      (g p.1).inner q (frameMap I x q (b i)) (frameMap I x q (b j)) = gco b g x i j p := by
    change _ = gco b g x i j (p.1,p.2)
    conv_rhs => rw [← he]
    simpa only [frameBasis_apply] using (gco_eq_frame b g x p.1 hq i j).symm
  change _ - κ*((g p.1).inner q (frameMap I x q (b (a 1))) (frameMap I x q (b (a 2)))*
      (g p.1).inner q (frameMap I x q (b (a 0))) (frameMap I x q (b (a 3)))-
    (g p.1).inner q (frameMap I x q (b (a 0))) (frameMap I x q (b (a 2)))*
      (g p.1).inner q (frameMap I x q (b (a 1))) (frameMap I x q (b (a 3)))) = _
  rw [hgij,hgij,hgij,hgij]
  rfl

include hF in
lemma curvatureDefect_chart_contDiffOn (κ : ℝ) (x : M) (a : Fin 4 → Fin n) :
    ContDiffOn ℝ ∞ (tensorTimeChart b (curvatureDefect (g := g) (D := D) (R := R) κ) x a)
      (dom I x) := by
  have hG := gco_contDiffOn b g hF.sm x
  exact ((curvatureJet_chart_contDiffOn b hF 0 x a).sub
    (contDiffOn_const.mul (((hG _ _).mul (hG _ _)).sub ((hG _ _).mul (hG _ _))))).congr
      (fun p hp => curvatureDefect_chart b hF κ x hp a)

include hF in
lemma curvatureDefectEnergy_chart_contDiffOn (κ : ℝ) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      curvatureDefectEnergy b (g := g) (D := D) (R := R) κ p.1 ((extChartAt I x).symm p.2))
      (dom I x) :=
  tensorNormSq_timeChart_contDiffOn b g hF.sm _ (curvatureDefect_chart_contDiffOn b hF κ) x

include hF in
lemma curvatureDefectEnergy_continuousOn (κ : ℝ) :
    ContinuousOn (fun p : ℝ × M => curvatureDefectEnergy b (g := g) (D := D) (R := R) κ p.1 p.2)
      (Ici 0 ×ˢ univ) :=
  tensorNormSq_time_continuousOn b g hF.sm _ (curvatureDefect_chart_contDiffOn b hF κ)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
