import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartScalar
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.EnergyFrame
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.EnergyAlgebra
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartFactors
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ScalarLaplacian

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
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

/-- The scalar diffusion term evaluated in an orthonormal coordinate frame. -/
noncomputable def curvatureEnergyLaplacian (m : ℕ) (t : ℝ) (x : M) : ℝ :=
  lap (Dco I (energyBasis b g t x) x) (gco (energyBasis b g t x) g x)
    (invMat (gco (energyBasis b g t x) g x))
    (fun p : ℝ × E => curvatureEnergy b (g := g) (D := D) (R := R) m p.1
      ((extChartAt I x).symm p.2)) (t,extChartAt I x x)

variable (hF : NormalizedFlow g D R ρ) (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

lemma energyFrame_val (m : ℕ) (t : ℝ) (x : M) :
    (Shi.inner (normalizedChartData (energyBasis b g t x) hF hρ x).P
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N m)
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N m)).1 =
      resU _ (fun p : ℝ × E => curvatureEnergy b (g := g) (D := D) (R := R) m p.1
        ((extChartAt I x).symm p.2)) := by
  funext p
  rw [chartEnergy_val]
  exact curvatureEnergy_eq_basis _ _ m _ _

lemma energyFrame_laplacian (m : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    chartEval x (energyPoint ht x)
      ((normalizedChartData (energyBasis b g t x) hF hρ x).lap0
        (Shi.inner (normalizedChartData (energyBasis b g t x) hF hρ x).P
          ((normalizedChartData (energyBasis b g t x) hF hρ x).N m)
          ((normalizedChartData (energyBasis b g t x) hF hρ x).N m))) =
      curvatureEnergyLaplacian b (g := g) (D := D) (R := R) m t x :=
  congrFun (chart_laplacian_val _ hF hρ x _ _ (energyFrame_val b hF hρ m t x)) (energyPoint ht x)

lemma energyFrame_derivative (m : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s => curvatureEnergy b (g := g) (D := D) (R := R) m s x)
      (chartEval x (energyPoint ht x)
        ((normalizedChartData (energyBasis b g t x) hF hρ x).dt
          (Shi.inner (normalizedChartData (energyBasis b g t x) hF hρ x).P
            ((normalizedChartData (energyBasis b g t x) hF hρ x).N m)
            ((normalizedChartData (energyBasis b g t x) hF hρ x).N m)))) t := by
  have hh := chart_energy_time_deriv (energyBasis b g t x) hF hρ x m (energyPoint ht x)
  dsimp only [energyPoint] at hh
  rw [extChartAt_to_inv] at hh
  apply hh.congr_of_eventuallyEq
  exact Eventually.of_forall (fun s => curvatureEnergy_eq_basis _ _ m s x)

include hF hρ

lemma curvatureEnergy_hasDerivAt (m : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s => curvatureEnergy b (g := g) (D := D) (R := R) m s x)
      (deriv (fun s => curvatureEnergy b (g := g) (D := D) (R := R) m s x) t) t :=
  (energyFrame_derivative b hF hρ m ht x).differentiableAt.hasDerivAt

/-- At a maximum of any constant linear combination of energies, the same
linear combination of their diffusion terms is nonpositive. -/
lemma energy_laplacian_at_max (m k : ℕ) (a c : ℝ) {t : ℝ} (ht : 0 < t) (x : M)
    (hmax : ∀ y, a*curvatureEnergy b (g := g) (D := D) (R := R) m t y +
      c*curvatureEnergy b (g := g) (D := D) (R := R) k t y ≤
        a*curvatureEnergy b (g := g) (D := D) (R := R) m t x +
          c*curvatureEnergy b (g := g) (D := D) (R := R) k t x) :
    a*curvatureEnergyLaplacian b (g := g) (D := D) (R := R) m t x +
      c*curvatureEnergyLaplacian b (g := g) (D := D) (R := R) k t x ≤ 0 := by
  let e := energyBasis b g t x
  let A := normalizedChartData e hF hρ x
  let p := energyPoint (I := I) ht x
  let F (j : ℕ) := Shi.inner A.P (A.N j) (A.N j)
  let f (j : ℕ) (q : ℝ × E) := curvatureEnergy b (g := g) (D := D) (R := R) j q.1
    ((extChartAt I x).symm q.2)
  have hfv (j : ℕ) : (smoothAlg (chartDomain I x)).val (F j) = resU _ (f j) :=
    energyFrame_val b hF hρ j t x
  have hval : (a • F m+c • F k).1 = resU _ (fun q => a*f m q+c*f k q) := by
    change (smoothAlg (chartDomain I x)).val (a • F m+c • F k) = _
    rw [map_add, map_smul, map_smul, hfv, hfv]
    rfl
  have hdiff : ContDiffOn ℝ ∞ (fun q => a*f m q+c*f k q) (dom I x) :=
    (contDiffOn_const.mul (curvatureEnergy_chart_contDiffOn b hF m x)).add
      (contDiffOn_const.mul (curvatureEnergy_chart_contDiffOn b hF k x))
  have hloc : IsLocalMax (fun z => a*f m (t,z)+c*f k (t,z)) (extChartAt I x x) := by
    apply Eventually.of_forall
    intro z
    dsimp only [f]
    rw [extChartAt_to_inv]
    exact hmax _
  have hl := chart_laplacian_nonpos e (g := g) x _ hdiff ht (mem_extChartAt_target x) hloc
  have he := congrFun (chart_laplacian_val e hF hρ x _ _ hval) p
  change chartEval x p (A.lap0 (a • F m+c • F k)) = _ at he
  rw [normalized_laplacian_linear, map_add, map_smul, map_smul] at he
  rw [energyFrame_laplacian b hF hρ m ht x, energyFrame_laplacian b hF hρ k ht x] at he
  change a*curvatureEnergyLaplacian b m t x + c*curvatureEnergyLaplacian b k t x = _ at he
  exact he.trans_le hl

/-- Intrinsic differential inequalities with constants uniform in space and
time, assuming bounds for the lower-order energies. -/
theorem curvatureEnergy_evolution (m : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hρb : ∀ t > 0, |ρ t| ≤ K)
    (hlow : ∀ j, j < m ∨ j = 0 → ∀ t > 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) j t x ≤ K^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ∀ x,
      deriv (fun s => curvatureEnergy b (g := g) (D := D) (R := R) m s x) t ≤
        curvatureEnergyLaplacian b (g := g) (D := D) (R := R) m t x -
        2*curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x +
          C*(curvatureEnergy b (g := g) (D := D) (R := R) m t x+1) := by
  obtain ⟨C,hC,h⟩ := normalized_energy_bound n m K hK
  refine ⟨C,hC,?_⟩
  intro t ht x
  let e := energyBasis b g t x
  let A := normalizedChartData e hF hρ x
  let p := energyPoint (I := I) ht x
  let ev := chartEval x p
  obtain ⟨q,r,hqr,hq,hqt,heq⟩ := chart_normalizing_factor e hF hρ x p
  have hP (i j : Fin n) : |ev (A.P i j)| ≤ 1 := by
    change |invMat (gco (energyBasis b g t x) g x) i j (t,extChartAt I x x)| ≤ 1
    rw [energyBasis_inverse]
    split_ifs <;> norm_num
  have hN (j : ℕ) (hj : j < m ∨ j=0) (a : Fin (j+4) → Fin n) : |ev (A.N j a)| ≤ K := by
    have hb := energyFrame_component b hF hρ j ht x a
    refine hb.trans ?_
    have hs := Real.sqrt_le_sqrt (hlow j hj t ht x)
    simpa only [Real.sqrt_sq hK] using hs
  have he := h (smoothAlg (chartDomain I x)) A q r hqr hq hqt ev
    (curvatureEnergy b (g := g) (D := D) (R := R) m t x) heq hP (hρb t ht)
    (energyFrame_energy b hF hρ m ht x).symm (curvatureEnergy_nonneg b m t x) hN
    (energyFrame_component b hF hρ m ht x)
  have hdt := (energyFrame_derivative b hF hρ m ht x).deriv
  have hlap := energyFrame_laplacian b hF hρ m ht x
  have hnext : ev (Shi.inner A.P (A.cv (A.N m)) (A.cv (A.N m))) =
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x := by
    change (Shi.inner A.P (A.N (m+1)) (A.N (m+1))).1 p = _
    exact energyFrame_energy b hF hρ (m+1) ht x
  rw [← hdt, hlap, hnext] at he
  exact he

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
