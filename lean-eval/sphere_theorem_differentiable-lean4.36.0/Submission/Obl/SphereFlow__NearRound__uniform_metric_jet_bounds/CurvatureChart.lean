import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureJets
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorContraction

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
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : NormalizedFlow g D R ρ)
  (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

lemma chartConnection_val (x : M) (i j k : Fin n) :
    (smoothAlg (chartDomain I x)).val ((normalizedChartData b hF hρ x).Γ i j k) =
      resU _ (christ (Dco I b x) (gco b g x) (invMat (gco b g x)) i j k) := by
  change (smoothAlg (chartDomain I x)).val (christ _ _ _ i j k) = _
  dsimp only [normalizedChartData]
  rw [christ_map _ _ (fun k => dU _ ((0 : ℝ),b k))
    (fun _ _ => val_dDer (chartDomain_open (I := I) x) _ _)]
  erw [christ_map _ _ (fun k => dU _ ((0 : ℝ),b k))
    (fun _ f => resU_pd (chartDomain_open (I := I) x) (chartDomain_sub_dom x) _ f)]
  rfl

lemma chartCurvature_val (x : M) (i j k l : Fin n) :
    (smoothAlg (chartDomain I x)).val
      (riemLow (fun k => ⇑((normalizedChartData b hF hρ x).d k))
        (normalizedChartData b hF hρ x).g (normalizedChartData b hF hρ x).P i j k l) =
      resU _ (riemLow (Dco I b x) (gco b g x) (invMat (gco b g x)) i j k l) := by
  dsimp only [normalizedChartData]
  rw [riemLow_map _ _ (fun k => dU _ ((0 : ℝ),b k))
    (fun _ _ => val_dDer (chartDomain_open (I := I) x) _ _)]
  erw [riemLow_map _ _ (fun k => dU _ ((0 : ℝ),b k))
    (fun _ f => resU_pd (chartDomain_open (I := I) x) (chartDomain_sub_dom x) _ f)]
  rfl

/-- The chart algebra computes the actual geometric curvature derivatives. -/
lemma chartN_val (x : M) (m : ℕ) (a : Fin (m+4) → Fin n) :
    (smoothAlg (chartDomain I x)).val ((normalizedChartData b hF hρ x).N m a) =
      resU _ (tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) m) x a) := by
  induction m with
  | zero =>
    rw [NormalizedRFData.N, nab, rm, chartCurvature_val]
    funext p
    exact (curvatureJet_zero_chart b hF x (chartDomain_sub_dom x p.2) a).symm
  | succ m ih =>
    change (smoothAlg (chartDomain I x)).val
      (cov (fun k => ⇑((normalizedChartData b hF hρ x).d k))
        (normalizedChartData b hF hρ x).Γ ((normalizedChartData b hF hρ x).N m) a) = _
    rw [cov, map_sub, map_sum]
    have hd (i : Fin n) (s : smoothAlg (chartDomain I x)) :
        (smoothAlg (chartDomain I x)).val ((normalizedChartData b hF hρ x).d i s) =
          dU (chartDomain I x) ((0 : ℝ),b i) ((smoothAlg (chartDomain I x)).val s) := rfl
    simp only [map_sum, map_mul, chartConnection_val, hd, ih]
    rw [← resU_pd (chartDomain_open (I := I) x) (chartDomain_sub_dom x)]
    funext p
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, resU_apply]
    change Dco I b x (a 0)
        (tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) m) x (Fin.tail a)) p -
      ∑ l, ∑ j, christ (Dco I b x) (gco b g x) (invMat (gco b g x)) j (a 0) (a l.succ) p *
        tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) m)
          x (Function.update (Fin.tail a) l j) p = _
    exact (tensorTimeChart_covariantDerivative b g D hF.sm hF.tor hF.met
      (curvatureJet (g := g) (D := D) (R := R) m)
      (curvatureJet_chart_contDiffOn b hF m) x (chartDomain_sub_dom x p.2) a).symm

/-- The chart energy equals the globally defined tensor norm. -/
lemma chartEnergy_val (x : M) (m : ℕ) (p : chartDomain I x) :
    (Shi.inner (normalizedChartData b hF hρ x).P
      ((normalizedChartData b hF hρ x).N m) ((normalizedChartData b hF hρ x).N m)).1 p =
        curvatureEnergy b (g := g) (D := D) (R := R) m p.1.1 ((extChartAt I x).symm p.1.2) := by
  rw [inner_val]
  have hN (a : Fin (m+4) → Fin n) :
      ((normalizedChartData b hF hρ x).N m a).1 p =
        tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) m) x a p :=
    congrFun (chartN_val b hF hρ x m a) p
  simp only [hN]
  rw [curvatureEnergy, tensorNormSq_chart b (g p.1.1) _ x p.2.2,
    TensorNorm.pair_eq_inner]
  rfl

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
