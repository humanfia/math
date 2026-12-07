-- Adapted from this LOT tree, o060/x0157 at 85118ab, ForcedSlabMeasurement.lean.
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.ForcedCrossingBounds

/-! # Converting bounded pointwise crossing errors to expanding-slab measurements -/

noncomputable section
namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerContinuationData Submission.Lib.FiniteMorseApproximation
open Submission.Lib.CoulombTrialData
open MeasureTheory Set
open scoped Manifold ContDiff Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- Choose a single pointwise tolerance for the full space-time volume of
the prescribed slab. It works for every ordered pair and kinetic cap. -/
theorem approx_gains_subset_slab (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (h : OneForm I (M := M)) (ρ : ℝ → ℝ) K,
      approximateGains g h ρ K δ ⊆ slabGains g h ρ K n := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let T : ℝ := (n:ℝ)+1
  let V := g.vol.real univ
  let U := 8*T*V
  let δ := min 1 (accuracy n / (1+U))
  have hT : 0 < T := by dsimp only [T]; positivity
  have hV : 0 ≤ V := measureReal_nonneg
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hden : 0 < 1+U := by linarith
  have hδ : 0 < δ := lt_min one_pos (div_pos (by unfold accuracy; positivity) hden)
  have h1 : δ ≤ 1 := min_le_left ..
  have e : 2*T*(V*(4*δ^2)) ≤ accuracy n := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1:ℝ) (accuracy n/(1+U)))
    have hsq : δ^2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left h1 hδ.le,mul_one δ]
    calc
      _ = U*δ^2 := by dsimp [U]; ring
      _ ≤ U*δ := mul_le_mul_of_nonneg_left hsq hU
      _ ≤ accuracy n := by change δ*(1+U) ≤ _ at h; linarith only [h,hδ.le]
  refine ⟨δ,hδ,h1,?_⟩
  intro h ρ K b hb
  obtain ⟨B,Φ,hB,hΦ,spin,kin,mag,dir,action⟩ := hb
  let W : Cylinder I M := ⟨B,Φ,hB,hΦ⟩
  let f (t : ℝ) (x : M) := (∑ j, (W.connectionDefect g h ρ t x j)^2) + ‖W.spinorDefect g t x‖^2
  have nn (t : ℝ) (x : M) : 0 ≤ f t x := add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _)
  have bound (t : ℝ) (x : M) : f t x ≤ 4*δ^2 := by
    have bounds (j : Fin 3) : (W.connectionDefect g h ρ t x j)^2 ≤ δ^2 :=
      sq_le_sq' (abs_le.mp (mag t x j)).1 (abs_le.mp (mag t x j)).2
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => bounds j)
    have hv := pow_le_pow_left₀ (norm_nonneg _) (dir t x) 2
    change ‖W.spinorDefect g t x‖^2 ≤ δ^2 at hv
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    dsimp only [f]
    linarith
  have space (t : ℝ) : (∫ x, f t x ∂g.vol) ≤ V*(4*δ^2) := by
    calc
      _ ≤ ∫ _ : M, 4*δ^2 ∂g.vol :=
        integral_mono_of_nonneg (.of_forall (nn t)) (integrable_const _) (.of_forall (bound t))
      _ = _ := by rw [integral_const]; rfl
  refine ⟨B,Φ,hB,hΦ,fun t _ x => spin (t,x),kin T hT.le,?_,action⟩
  change (∫ t in -T..T, ∫ x, f t x ∂g.vol) ≤ accuracy n
  calc
    _ ≤ ∫ _ in -T..T, V*(4*δ^2) := by
      rw [intervalIntegral.integral_of_le (by linarith only [hT]),
        intervalIntegral.integral_of_le (by linarith only [hT])]
      exact integral_mono_of_nonneg (.of_forall fun t => integral_nonneg (nn t))
        (intervalIntegrable_const (μ := volume) (a := -T) (b := T) (c := V*(4*δ^2))).1 (.of_forall space)
    _ = 2*T*(V*(4*δ^2)) := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    _ ≤ _ := e

/-- A fixed drop ceiling determines the spinor and kinetic bound before the
measurement radius is chosen. Absolute crossing levels are unrestricted. -/
theorem forced_crossing_slab (h : OneForm I (M := M)) (p q D : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (ρ : ℝ → ℝ), UnitRamp p q ρ → ∀ l v : ℝ, l-v ≤ D →
        ForcedCrossing g h ρ δ l v → ∃ b ∈ slabGains g h ρ K n, v ≤ l+b := by
  obtain ⟨K,hK,est⟩ := forced_crossing_gain g h p q D
  refine ⟨K,hK,fun n => ?_⟩
  obtain ⟨δ,hδ,h1,measure⟩ := approx_gains_subset_slab g n
  refine ⟨δ,hδ,h1,fun ρ hρ l v d c => ?_⟩
  obtain ⟨b,hb,le⟩ := est ρ hρ l v δ hδ.le h1 d c
  exact ⟨b,measure h ρ K hb,le⟩

end Submission.Obl.Weinstein__forcedCrossingSlabBudget
