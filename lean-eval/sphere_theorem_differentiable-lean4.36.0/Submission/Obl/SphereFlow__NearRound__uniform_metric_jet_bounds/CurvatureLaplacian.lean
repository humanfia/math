import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.EnergyEvolution
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorLaplacian
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.EllipticInterpolation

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
  (hF : NormalizedFlow g D R ρ) (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

include hF hρ

lemma curvatureEnergy_laplacian_lower (m : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    2*curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x -
      (2*(n : ℝ)^(m+4)*(n : ℝ)^(m+4)*n*n*
        Real.sqrt (curvatureEnergy b (g := g) (D := D) (R := R) (m+2) t x))*
          Real.sqrt (curvatureEnergy b (g := g) (D := D) (R := R) m t x) ≤
      curvatureEnergyLaplacian b (g := g) (D := D) (R := R) m t x := by
  let e := energyBasis b g t x
  let A := normalizedChartData e hF hρ x
  let p := energyPoint (I := I) ht x
  let ev := chartEval x p
  obtain ⟨q,r,hqr,hq,hqt,heq⟩ := chart_normalizing_factor e hF hρ x p
  have hP (i j : Fin n) : |ev (A.P i j)| ≤ 1 := by
    change |invMat (gco (energyBasis b g t x) g x) i j (t,extChartAt I x x)| ≤ 1
    rw [energyBasis_inverse]
    split_ifs <;> norm_num
  have hid := normalized_tensor_laplacian A q r hqr hq hqt ev heq (A.N m)
  have hnext : ev (Shi.inner A.P (A.cv (A.N m)) (A.cv (A.N m))) =
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x := by
    change (Shi.inner A.P (A.N (m+1)) (A.N (m+1))).1 p = _
    exact energyFrame_energy b hF hρ (m+1) ht x
  rw [energyFrame_laplacian b hF hρ m ht x, hnext] at hid
  have hb := tensor_laplacian_pair_bound A ev (A.N m)
    (Real.sqrt_nonneg (curvatureEnergy b (g := g) (D := D) (R := R) m t x)) hP
    (energyFrame_component b hF hρ m ht x)
    (energyFrame_component b hF hρ (m+2) ht x)
  have hl := (neg_le_neg hb).trans (neg_abs_le (ev (Shi.inner A.P (A.N m) (A.lp (A.N m)))))
  rw [hid]
  nlinarith

/-- Uniform higher energies give the two lower Laplacian estimates needed for
compact interpolation. -/
theorem curvatureEnergy_laplacian_bounds
    (hu : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) m t x ≤ B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t > 0, ∀ x,
      2*curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x -
        C*Real.sqrt (curvatureEnergy b (g := g) (D := D) (R := R) m t x) ≤
      curvatureEnergyLaplacian b (g := g) (D := D) (R := R) m t x) ∧
      (∀ t > 0, ∀ x, -C ≤
        curvatureEnergyLaplacian b (g := g) (D := D) (R := R) (m+1) t x) := by
  obtain ⟨B₁,hB₁,hb₁⟩ := hu (m+1)
  obtain ⟨B₂,hB₂,hb₂⟩ := hu (m+2)
  obtain ⟨B₃,hB₃,hb₃⟩ := hu (m+3)
  let c (j : ℕ) := 2*(n : ℝ)^(j+4)*(n : ℝ)^(j+4)*n*n
  have hc (j : ℕ) : 0 ≤ c j := by dsimp [c]; positivity
  let C₀ := c m*Real.sqrt B₂
  let C₁ := c (m+1)*Real.sqrt B₃*Real.sqrt B₁
  have hC₀ : 0 ≤ C₀ := mul_nonneg (hc m) (Real.sqrt_nonneg _)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (hc _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine ⟨C₀+C₁,add_nonneg hC₀ hC₁,?_,?_⟩
  · intro t ht x
    have hl := curvatureEnergy_laplacian_lower b hF hρ m ht x
    have hs := Real.sqrt_le_sqrt (hb₂ t ht.le x)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (hc m))
      (Real.sqrt_nonneg (curvatureEnergy b (g := g) (D := D) (R := R) m t x))
    have he := mul_nonneg hC₁
      (Real.sqrt_nonneg (curvatureEnergy b (g := g) (D := D) (R := R) m t x))
    dsimp only [C₀,c] at hm ⊢
    nlinarith
  · intro t ht x
    have hl := curvatureEnergy_laplacian_lower b hF hρ (m+1) ht x
    have hs₁ := Real.sqrt_le_sqrt (hb₁ t ht.le x)
    have hs₃ := Real.sqrt_le_sqrt (hb₃ t ht.le x)
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hs₃ (hc (m+1))) hs₁
      (Real.sqrt_nonneg (curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x))
      (mul_nonneg (hc _) (Real.sqrt_nonneg _))
    have hn := curvatureEnergy_nonneg b (g := g) (D := D) (R := R) (m+2) t x
    dsimp only [C₁,c] at hm ⊢
    nlinarith

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
