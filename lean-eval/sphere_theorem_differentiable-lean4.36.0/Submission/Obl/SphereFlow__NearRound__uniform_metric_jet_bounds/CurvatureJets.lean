import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorRegularity
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartRing
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Intrinsic

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi.Intr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : NormalizedFlow g D R ρ)

/-- The geometric curvature tensor and its successive covariant derivatives. -/
noncomputable def curvatureJet : (m : ℕ) → ℝ → (x : M) →
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m+4) => TangentSpace I x) ℝ
  | 0, t, x => rmML (E := E) (bil (E := E) ((g t).inner x)) (R t x)
  | m+1, t, x => tensorCovariantDerivative (curvatureJet m t) (D t) x

include hF in
lemma curvatureJet_zero_chart (x : M) {p : ℝ × E} (hp : p ∈ dom I x)
    (a : Fin 4 → Fin n) :
    tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) 0) x a p =
      riemLow (Dco I b x) (gco b g x) (invMat (gco b g x)) (a 0) (a 1) (a 2) (a 3) p := by
  let q := (extChartAt I x).symm p.2
  have hq : q ∈ (chartAt H x).source := mem_source_of_mem_target hp.2
  have he : extChartAt I x q = p.2 := (extChartAt I x).right_inv hp.2
  have hcoord := coord_riemLow (g p.1) (slice_contMDiff g (Ici 0) hF.sm hp.1)
    (D p.1) (hF.cs p.1 hp.1) (hF.tor p.1 hp.1) (hF.met p.1 hp.1)
    (R p.1) (hF.curv p.1 hp.1) b x q hq (a 0) (a 1) (a 2) (a 3)
  have hslice := riemLow_slice (isOpen_target x) b (gco_contDiffOn b g hF.sm x)
    (det_ne_zero_dom b g x) hp.1 hp.2 (a 0) (a 1) (a 2) (a 3)
  rw [he] at hcoord
  exact hcoord.trans hslice

include hF in
lemma riemLow_normalized_contDiffOn (x : M) (i j k l : Fin n) :
    ContDiffOn ℝ ∞ (riemLow (Dco I b x) (gco b g x) (invMat (gco b g x)) i j k l)
      (dom I x) := by
  have hG := gco_contDiffOn b g hF.sm x
  have hP := invMat_contDiffOn hG (det_ne_zero_dom b g x)
  have hK (u v w : Fin n) : ContDiffOn ℝ ∞
      (chrisK (Dco I b x) (gco b g x) u v w) (dom I x) := by
    unfold chrisK
    exact (((pd_contDiffOn (uniqueDiffOn_dom x) (hG _ _) _).add
      (pd_contDiffOn (uniqueDiffOn_dom x) (hG _ _) _)).sub
      (pd_contDiffOn (uniqueDiffOn_dom x) (hG _ _) _)).const_smul (1/2 : ℝ)
  have hQ (u v w z : Fin n) : ContDiffOn ℝ ∞
      (fun p => ∑ a, ∑ c, invMat (gco b g x) a c p *
        chrisK (Dco I b x) (gco b g x) u v a p *
        chrisK (Dco I b x) (gco b g x) w z c p) (dom I x) :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ =>
      ((hP a c).mul (hK u v a)).mul (hK w z c)
  unfold riemLow
  change ContDiffOn ℝ ∞ (fun p => _) _
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]
  exact (((pd_contDiffOn (uniqueDiffOn_dom x) (hK _ _ _) _).sub
    (pd_contDiffOn (uniqueDiffOn_dom x) (hK _ _ _) _)).sub (hQ _ _ _ _)).add (hQ _ _ _ _)

include hF in
lemma curvatureJet_chart_contDiffOn (m : ℕ) (x : M) (a : Fin (m+4) → Fin n) :
    ContDiffOn ℝ ∞ (tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) m) x a)
      (dom I x) := by
  induction m generalizing x with
  | zero =>
    exact (riemLow_normalized_contDiffOn b hF x (a 0) (a 1) (a 2) (a 3)).congr
      (fun p hp => curvatureJet_zero_chart b hF x hp a)
  | succ m ih =>
    exact tensorTimeChart_covariantDerivative_contDiffOn b g D hF.sm hF.tor hF.met
      (curvatureJet (g := g) (D := D) (R := R) m) (fun x a => ih x a) x a

/-- The globally defined squared norm of a curvature derivative. -/
noncomputable def curvatureEnergy (m : ℕ) (t : ℝ) (x : M) : ℝ :=
  tensorNormSq b (g t)
    (nativeTensorField (I := I) (curvatureJet (g := g) (D := D) (R := R) m t)) x

lemma curvatureEnergy_nonneg (m : ℕ) (t : ℝ) (x : M) :
    0 ≤ curvatureEnergy b (g := g) (D := D) (R := R) m t x :=
  tensorNormSq_nonneg (by simpa using Module.finrank_eq_card_basis b) b (g t) _ x

/-- The scalar energy is independent of the fixed basis used to define it. -/
lemma curvatureEnergy_eq_basis (e : Module.Basis (Fin n) ℝ E) (m : ℕ) (t : ℝ) (x : M) :
    curvatureEnergy b (g := g) (D := D) (R := R) m t x =
      curvatureEnergy e (g := g) (D := D) (R := R) m t x := by
  apply TensorNorm.pair_eq_basis
  exact (gram_posDef b (bil (E := E) ((g t).inner x))
    (fun v w => (g t).symm x v w) (fun v hv => (g t).pos x v hv)).det_pos.ne'

include hF in
lemma curvatureEnergy_chart_contDiffOn (m : ℕ) (x : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      curvatureEnergy b (g := g) (D := D) (R := R) m p.1 ((extChartAt I x).symm p.2))
      (dom I x) :=
  tensorNormSq_timeChart_contDiffOn b g hF.sm _ (curvatureJet_chart_contDiffOn b hF m) x

include hF in
lemma curvatureEnergy_continuousOn (m : ℕ) :
    ContinuousOn (fun p : ℝ × M => curvatureEnergy b (g := g) (D := D) (R := R) m p.1 p.2)
      (Ici 0 ×ˢ univ) :=
  tensorNormSq_time_continuousOn b g hF.sm _ (curvatureJet_chart_contDiffOn b hF m)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
