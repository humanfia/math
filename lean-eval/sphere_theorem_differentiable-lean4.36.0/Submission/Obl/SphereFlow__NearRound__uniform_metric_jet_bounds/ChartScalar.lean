import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureChart

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Evaluation of a smooth chart function. -/
def chartEval (x : M) (p : chartDomain I x) : smoothAlg (chartDomain I x) →ₐ[ℝ] ℝ where
  toFun f := f.1 p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma chart_derivation_eval (x : M) (p : chartDomain I x)
    (F : smoothAlg (chartDomain I x)) (f : ℝ × E → ℝ)
    (hF : F.1 = resU _ f) (v : ℝ × E) :
    chartEval x p (dDer (chartDomain_open x) v F) = pd (dom I x) v f p := by
  change dU (chartDomain I x) v F.1 p = _
  rw [hF, ← resU_pd (chartDomain_open (I := I) x) (chartDomain_sub_dom x)]
  rfl

variable {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : NormalizedFlow g D R ρ)
  (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

lemma chart_laplacian_val (x : M) (F : smoothAlg (chartDomain I x))
    (f : ℝ × E → ℝ) (he : F.1 = resU _ f) :
    (smoothAlg (chartDomain I x)).val ((normalizedChartData b hF hρ x).lap0 F) =
      resU _ (lap (Dco I b x) (gco b g x) (invMat (gco b g x)) f) := by
  change (smoothAlg (chartDomain I x)).val (lap _ _ _ F) = _
  dsimp only [normalizedChartData]
  rw [lap_map _ _ (fun k => dU _ ((0 : ℝ),b k))
    (fun _ _ => val_dDer (chartDomain_open (I := I) x) _ _)]
  rw [show (smoothAlg (chartDomain I x)).val F = resU _ f from he]
  erw [lap_map _ _ (fun k => dU _ ((0 : ℝ),b k))
    (fun _ v => resU_pd (chartDomain_open (I := I) x) (chartDomain_sub_dom x) _ v)]
  rfl

lemma chart_energy_time_deriv (x : M) (m : ℕ) (p : chartDomain I x) :
    HasDerivAt (fun t => curvatureEnergy b (g := g) (D := D) (R := R) m t
      ((extChartAt I x).symm p.1.2))
      (chartEval x p ((normalizedChartData b hF hρ x).dt
        (Shi.inner (normalizedChartData b hF hρ x).P
          ((normalizedChartData b hF hρ x).N m) ((normalizedChartData b hF hρ x).N m)))) p.1.1 := by
  have he : (Shi.inner (normalizedChartData b hF hρ x).P
      ((normalizedChartData b hF hρ x).N m) ((normalizedChartData b hF hρ x).N m)).1 =
      resU _ (fun q : ℝ × E => curvatureEnergy b (g := g) (D := D) (R := R) m q.1
        ((extChartAt I x).symm q.2)) :=
    funext (chartEnergy_val b hF hρ x m)
  change HasDerivAt _ (chartEval x p (dDer (chartDomain_open x) ((1 : ℝ),(0 : E)) _)) _
  rw [chart_derivation_eval x p _ _ he]
  exact hasDerivAt_time (isOpen_target x) (curvatureEnergy_chart_contDiffOn b hF m x)
    p.2.1 p.2.2

lemma chart_laplacian_nonpos (x : M) (f : ℝ × E → ℝ)
    (hf : ContDiffOn ℝ ∞ f (dom I x)) {t : ℝ} (ht : 0 < t) {y : E}
    (hy : y ∈ (extChartAt I x).target) (hmax : IsLocalMax (fun z => f (t,z)) y) :
    lap (Dco I b x) (gco b g x) (invMat (gco b g x)) f (t,y) ≤ 0 := by
  have hneg (v : ℝ × E) (f : ℝ × E → ℝ) :
      EqOn (pd (dom I x) v (-f)) (-pd (dom I x) v f) (dom I x) := by
    intro q hq
    change (fderivWithin ℝ (-f) (dom I x) q) v = -(fderivWithin ℝ f (dom I x) q) v
    rw [fderivWithin_neg (uniqueDiffOn_dom x q hq)]
    rfl
  have hp : (t,y) ∈ dom I x := ⟨ht.le,hy⟩
  have hn1 (i : Fin n) : Dco I b x i (-f) (t,y) = -Dco I b x i f (t,y) :=
    hneg ((0 : ℝ),b i) f hp
  have hn2 (i j : Fin n) : Dco I b x i (Dco I b x j (-f)) (t,y) =
      -Dco I b x i (Dco I b x j f) (t,y) := by
    change (fderivWithin ℝ (pd (dom I x) ((0 : ℝ),b j) (-f)) (dom I x) (t,y)) (0,b i) = _
    rw [fderivWithin_congr' (hneg ((0 : ℝ),b j) f) hp]
    exact hneg ((0 : ℝ),b i) (Dco I b x j f) hp
  have hmin : IsLocalMin (fun z => (-f) (t,z)) y := hmax.neg
  have hgrad (i : Fin n) : Dco I b x i (-f) (t,y) = 0 :=
    pd_eq_zero_of_isLocalMin (isOpen_target x) hf.neg ht hy hmin (b i)
  have hP : (Matrix.of fun i j => invMat (gco b g x) i j (t,y)).PosDef := by
    convert (gram_posDef_of_mem b g x (p := (t,y)) hy).inv using 1
    ext i j
    rfl
  have hL : 0 ≤ lap (Dco I b x) (gco b g x) (invMat (gco b g x)) (-f) (t,y) := by
    rw [lap_apply_point]
    simp only [hgrad, mul_zero, Finset.sum_const_zero, sub_zero]
    exact sum_mul_nonneg_of_posDef _ _ hP
      (fun c => hessian_nonneg_of_isLocalMin (isOpen_target x) b hf.neg ht hy hmin c)
  have he : lap (Dco I b x) (gco b g x) (invMat (gco b g x)) (-f) (t,y) =
      -lap (Dco I b x) (gco b g x) (invMat (gco b g x)) f (t,y) := by
    simp only [lap_apply_point, hn1, hn2, mul_neg,
      Finset.sum_neg_distrib, neg_sub_neg]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
