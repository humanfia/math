import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.DefectLaplacian
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureDecay
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureBase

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

set_option maxHeartbeats 600000 in
theorem curvatureEnergy_first_decay
    (hu : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) m t x ≤ B)
    (κ : ℝ) {B δ : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ≥ 0, ∀ x,
      curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x ≤ B*Real.exp (-δ*t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) 1 t x ≤ K*Real.exp (-(δ/2)*t) := by
  let u := curvatureDefectEnergy b (g := g) (D := D) (R := R) κ
  let v := curvatureEnergy b (g := g) (D := D) (R := R) 1
  let Lu := curvatureDefectLaplacian b (g := g) (D := D) (R := R) κ
  let Lv := curvatureEnergyLaplacian b (g := g) (D := D) (R := R) 1
  obtain ⟨B₂,hB₂,hb₂⟩ := hu 2
  obtain ⟨C,hC,-,hL₁⟩ := curvatureEnergy_laplacian_bounds b hF hρ hu 0
  let A := 2*(n : ℝ)^4*(n : ℝ)^4*n*n*Real.sqrt B₂
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hLu (t : ℝ) (ht : 0 < t) (x : M) : 2*v t x-A*Real.sqrt (u t x) ≤ Lu t x := by
    have hl := curvatureDefect_laplacian_lower b hF hρ κ ht x
    have hs := Real.sqrt_le_sqrt (hb₂ t ht.le x)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(n : ℝ)^4*(n : ℝ)^4*n*n))
      (Real.sqrt_nonneg (u t x))
    dsimp only [A]
    nlinarith
  have huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ici 0 ×ˢ univ) :=
    curvatureDefectEnergy_continuousOn b hF κ
  have hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ici 0 ×ˢ univ) :=
    curvatureEnergy_continuousOn b hF 1
  have htail (t : ℝ) (ht : 1 ≤ t) (x : M) :
      v t x ≤ ((C+A*Real.sqrt B)/2+B)*Real.exp (-(δ/2)*t) := by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    let ε := Real.exp (-(δ/2)*t)
    have hε : 0 < ε := Real.exp_pos _
    have hexp : Real.exp (-δ*t) = ε^2 := by
      dsimp only [ε]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hub (y : M) : 0 ≤ u t y ∧ u t y ≤ B*ε^2 :=
      ⟨curvatureDefectEnergy_nonneg b κ t y, by simpa only [hexp] using hb t ht0.le y⟩
    have hs (y : M) : Real.sqrt (u t y) ≤ Real.sqrt B*ε := by
      have hh := Real.sqrt_le_sqrt (hub y).2
      rwa [Real.sqrt_mul hB, Real.sqrt_sq hε.le] at hh
    have hcu : Continuous (u t) := by
      change Continuous ((fun p : ℝ × M => u p.1 p.2) ∘ (fun y : M => (t,y)))
      exact huc.comp_continuous (show Continuous (fun y : M => (t,y)) from
        continuous_const.prodMk continuous_id) (fun _ => ⟨ht0.le,mem_univ _⟩)
    have hcv : Continuous (v t) := by
      change Continuous ((fun p : ℝ × M => v p.1 p.2) ∘ (fun y : M => (t,y)))
      exact hvc.comp_continuous (show Continuous (fun y : M => (t,y)) from
        continuous_const.prodMk continuous_id) (fun _ => ⟨ht0.le,mem_univ _⟩)
    exact elliptic_interpolation (u t) (v t) (Lu t) (Lv t) hε hcu hcv hub
      (fun y => by
        have he := hLu t ht0 y
        have hm := mul_le_mul_of_nonneg_left (hs y) hA
        change 2*v t y-(A*Real.sqrt B)*ε ≤ Lu t y
        nlinarith)
      (hL₁ t ht0) (fun y hmax => defect_laplacian_at_max b hF hρ κ ε⁻¹ ht0 y hmax) x
  exact global_decay_of_tail v (a := 1) (δ := δ/2) zero_le_one hvc htail

/-- Every positive-order curvature energy decays at some positive exponential rate. -/
theorem positive_curvature_energy_decay
    (hu : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) m t x ≤ B)
    (κ : ℝ) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hb : ∀ t ≥ 0, ∀ x,
      curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x ≤ B*Real.exp (-δ*t)) :
    ∀ m : ℕ, ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ t ≥ 0, ∀ x,
      curvatureEnergy b (g := g) (D := D) (R := R) (m+1) t x ≤ K*Real.exp (-ε*t) := by
  intro m
  induction m with
  | zero =>
    obtain ⟨K,hK,hk⟩ := curvatureEnergy_first_decay b hF hρ hu κ hB hb
    exact ⟨K,δ/2,hK,by positivity,hk⟩
  | succ m ih =>
    obtain ⟨K,ε,hK,hε,hk⟩ := ih
    obtain ⟨L,hL,hl⟩ := curvatureEnergy_decay_step b hF hρ hu (m+1) hK hk
    exact ⟨L,ε/2,hL,by positivity,hl⟩

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
