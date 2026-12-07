import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureLaplacian
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.UniformCurvatureEnergy

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
  (hF : NormalizedFlow g D R ρ) (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

include hF hρ

set_option maxHeartbeats 1000000 in
/-- Exponential decay propagates to the next covariant derivative using only
uniform bounds on the higher derivatives and compact elliptic interpolation. -/
theorem curvatureEnergy_decay_step
    (hu : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) m t x ≤ B)
    (m : ℕ) {B δ : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) m t x ≤ B*Real.exp (-δ*t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x ≤
        K*Real.exp (-(δ/2)*t) := by
  let U := curvatureEnergy b (g := g) (D := D) (R := R)
  let L := curvatureEnergyLaplacian b (g := g) (D := D) (R := R)
  obtain ⟨C,hC,hL₀,hL₁⟩ := curvatureEnergy_laplacian_bounds b hF hρ hu m
  have hc (j : ℕ) : ContinuousOn (fun p : ℝ × M => U j p.1 p.2) (Ici 0 ×ˢ univ) :=
    curvatureEnergy_continuousOn b hF j
  have htail (t : ℝ) (ht : 1 ≤ t) (x : M) :
      U (m+1) t x ≤ ((C+C*Real.sqrt B)/2+B)*Real.exp (-(δ/2)*t) := by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    let ε := Real.exp (-(δ/2)*t)
    have hε : 0 < ε := Real.exp_pos _
    have hexp : Real.exp (-δ*t) = ε^2 := by
      dsimp only [ε]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hub (y : M) : 0 ≤ U m t y ∧ U m t y ≤ B*ε^2 :=
      ⟨curvatureEnergy_nonneg b m t y, by simpa only [hexp] using hb t ht0.le y⟩
    have hs (y : M) : Real.sqrt (U m t y) ≤ Real.sqrt B*ε := by
      have hh := Real.sqrt_le_sqrt (hub y).2
      rwa [Real.sqrt_mul hB, Real.sqrt_sq hε.le] at hh
    have hcont (j : ℕ) : Continuous (U j t) := by
      change Continuous ((fun p : ℝ × M => U j p.1 p.2) ∘ (fun y : M => (t,y)))
      exact (hc j).comp_continuous (show Continuous (fun y : M => (t,y)) from
        continuous_const.prodMk continuous_id)
        (fun _ => ⟨ht0.le,mem_univ _⟩)
    exact elliptic_interpolation (U m t) (U (m+1) t) (L m t) (L (m+1) t)
      hε (hcont m) (hcont (m+1)) hub
      (fun y => by
        have he := hL₀ t ht0 y
        have hm := mul_le_mul_of_nonneg_left (hs y) hC
        change 2*U (m+1) t y-(C*Real.sqrt B)*ε ≤ L m t y
        nlinarith)
      (hL₁ t ht0)
      (fun y hmax => by
        simpa only [one_mul] using energy_laplacian_at_max b hF hρ (m+1) m 1 ε⁻¹ ht0 y
          (by simpa only [one_mul] using hmax)) x
  exact global_decay_of_tail (U (m+1)) (a := 1) (δ := δ/2)
    zero_le_one (hc (m+1)) htail

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
