import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureChart
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartOrthonormal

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

/-- A fixed coordinate basis chosen to be orthonormal at one evaluation point. -/
noncomputable def energyBasis (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (t : ℝ) (x : M) : Module.Basis (Fin n) ℝ E :=
  (exists_chart_orthonormal_basis (by simpa using Module.finrank_eq_card_basis b)
    (g t) x (mem_extChartAt_target x)).choose

lemma energyBasis_orthonormal (t : ℝ) (x : M) (i j : Fin n) :
    gco (energyBasis b g t x) g x i j (t,extChartAt I x x) = if i=j then 1 else 0 :=
  (exists_chart_orthonormal_basis (by simpa using Module.finrank_eq_card_basis b)
    (g t) x (mem_extChartAt_target x)).choose_spec i j

lemma energyBasis_inverse (t : ℝ) (x : M) (i j : Fin n) :
    invMat (gco (energyBasis b g t x) g x) i j (t,extChartAt I x x) = if i=j then 1 else 0 := by
  have he : (Matrix.of fun i j => gco (energyBasis b g t x) g x i j (t,extChartAt I x x)) = 1 := by
    ext i j
    exact energyBasis_orthonormal b t x i j
  change ((Matrix.of fun i j => gco (energyBasis b g t x) g x i j (t,extChartAt I x x))⁻¹) i j = _
  rw [he]
  simp [Matrix.one_apply]

variable (hF : NormalizedFlow g D R ρ) (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

/-- The chart point at the center of its own chart. -/
noncomputable def energyPoint {t : ℝ} (ht : 0 < t) (x : M) : chartDomain I x :=
  ⟨(t,extChartAt I x x),ht,mem_extChartAt_target x⟩

lemma energyFrame_energy (m : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    (Shi.inner (normalizedChartData (energyBasis b g t x) hF hρ x).P
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N m)
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N m)).1 (energyPoint ht x) =
      curvatureEnergy b (g := g) (D := D) (R := R) m t x := by
  rw [chartEnergy_val]
  dsimp only [energyPoint]
  rw [extChartAt_to_inv]
  exact curvatureEnergy_eq_basis _ _ m t x

/-- In the orthonormal evaluation frame each component is bounded by the
square root of the intrinsic curvature energy. -/
lemma energyFrame_component (m : ℕ) {t : ℝ} (ht : 0 < t) (x : M)
    (a : Fin (m+4) → Fin n) :
    |((normalizedChartData (energyBasis b g t x) hF hρ x).N m a).1 (energyPoint ht x)| ≤
      Real.sqrt (curvatureEnergy b (g := g) (D := D) (R := R) m t x) := by
  let e := energyBasis b g t x
  let A := normalizedChartData e hF hρ x
  let p := energyPoint (I := I) ht x
  have hG : (Matrix.of fun i j => (A.g i j).1 p).PosDef := by
    change (Matrix.of fun i j => gco e g x i j (t,extChartAt I x x)).PosDef
    exact gram_posDef_of_mem e g x (mem_extChartAt_target x)
  have hGP (i j : Fin n) : ∑ k, (A.g i k).1 p*(A.P k j).1 p = if i=j then 1 else 0 := by
    change ∑ k, gco (energyBasis b g t x) g x i k (t,extChartAt I x x) *
      invMat (gco (energyBasis b g t x) g x) k j (t,extChartAt I x x) = _
    simp only [energyBasis_orthonormal, energyBasis_inverse]
    simp
  have hs := sq_le_inner (fun i j => (A.g i j).1 p) (fun i j => (A.P i j).1 p)
    hG hGP (fun a => (A.N m a).1 p) a
  have hgg (i : Fin n) : (A.g i i).1 p = 1 := by
    exact (energyBasis_orthonormal b t x i i).trans (if_pos rfl)
  rw [← Shi.Intr.inner_val, energyFrame_energy b hF hρ m ht x] at hs
  simp only [hgg, Finset.prod_const_one, mul_one] at hs
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
