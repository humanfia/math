-- Adapted from: here:o289 (LOT obligation o289 `k4_profile_adapted_potential_completion`,
-- session x1047, origin/x1047 6e5ed6a3, file
-- Submission/Obl/k4_profile_adapted_potential_completion/BroadKakeya.lean; written by x1047).
-- Only the namespace and the import of BreadthTriples changed.
import Submission.Lib.K4ContinuousKakeya
import Submission.Lib.K4NativeBaseKakeya.BreadthTriples

/-!
# Trilinear Kakeya over broad cells (x1047)

LA-3 of the o289 audit (DMs with x1051, 04:49-05:25Z): the accepted cell form
`Submission.Lib.K4ContinuousKakeya.incidence_kakeya` with `n = 3`, for line directions
`dirOf ∘ vel`, whose triple hypothesis `hsucc` is discharged by `BreadthTriples.le_pi_det` on
every cell where the incidences' velocity law is broad (every `η`-strip complement carries mass
at least `cb j`). The line-prior / incidence-duration normalisation (`θ` versus `inc`) and the
density brackets on cells stay explicit for the caller.
-/

namespace Submission.Lib.K4NativeBaseKakeya.BroadKakeya

open MeasureTheory Set
open scoped ENNReal NNReal
open Submission.Lib.K4ContinuousKakeya
open Submission.Lib.K4NativeBaseKakeya.BreadthTriples

noncomputable section

/-- **Broad-cell trilinear Kakeya.** With line directions `dirOf (vel l)`, if on each cell `E j`
(`j ∈ s`) the velocity law of the incidences of `Λ` landing in `E j` has every `η`-strip
complement of mass at least `cb j`, then
`∑ⱼ vol (E j) * (β * cb j ^ 2 * inc Γⱼ / c³)^{1/2} ≤ 8 C r³ θ(Λ)^{3/2}` (up to the
`ofReal` coercions), where `β = η² / (1 + Vmax²)^{3/2}` and `Γⱼ` is the set of incidences of
`Λ` landing in `E j`. -/
theorem broad_cells_kakeya {C : ℝ} (hC0 : 0 ≤ C) (hC : FiniteMK 3 C)
    {α : Type*} [MeasurableSpace α] (θ : Measure α) [IsFiniteMeasure θ]
    (inc : Measure (α × ℝ)) [IsFiniteMeasure inc]
    (Φ : α × ℝ → EuclideanSpace ℝ (Fin 3)) (hΦ : Measurable Φ)
    (a : α → EuclideanSpace ℝ (Fin 3)) (ha : Measurable a)
    (vel : α → ℝ × ℝ) (hvel : Measurable vel)
    {B : ℝ} (hB : ∀ l, ‖a l‖ ≤ B) {r : ℝ} (hr : 0 < r) (R : ℝ)
    (Λ : Set α) (hΛ : MeasurableSet Λ)
    {ι : Type*} (s : Finset ι) (E : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hEm : ∀ j ∈ s, MeasurableSet (E j)) (hEd : (s : Set ι).PairwiseDisjoint E)
    (hER : ∀ j ∈ s, E j ⊆ Metric.closedBall 0 R)
    (c : ℝ≥0) (hc : 0 < c)
    (hpush : ∀ j ∈ s, (inc.restrict {ω | ω.1 ∈ Λ ∧ Φ ω ∈ E j}).map Prod.fst ≤ c • θ.restrict Λ)
    (htube : ∀ j ∈ s, ∀ ω : α × ℝ, ω.1 ∈ Λ → Φ ω ∈ E j → ∀ x ∈ E j,
      x ∈ tube r (a ω.1) (dirOf (vel ω.1)))
    {Vmax : ℝ} (hVmax : ∀ l ∈ Λ, (vel l).1 ^ 2 + (vel l).2 ^ 2 ≤ Vmax ^ 2)
    {η : ℝ} (hη : 0 < η) (cb : ι → ℝ≥0∞)
    (hbroad : ∀ j ∈ s, ∀ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      cb j ≤ ((inc.restrict {ω | ω.1 ∈ Λ ∧ Φ ω ∈ E j}).map (fun ω => vel ω.1)) (strip p u η)ᶜ) :
    ∑ j ∈ s, volume (E j) *
        (ENNReal.ofReal (η ^ 2 / (Real.sqrt (1 + Vmax ^ 2)) ^ 3) *
          (cb j ^ 2 * inc {ω | ω.1 ∈ Λ ∧ Φ ω ∈ E j}) / (c : ℝ≥0∞) ^ 3) ^
          ((1 : ℝ) / ((3 : ℕ) - 1 : ℝ)) ≤
      ENNReal.ofReal (2 ^ 3 * C * r ^ 3) *
        ∏ _i : Fin 3, θ Λ ^ ((1 : ℝ) / ((3 : ℕ) - 1 : ℝ)) := by
  have hvel' : Measurable fun ω : α × ℝ => vel ω.1 := hvel.comp measurable_fst
  refine incidence_kakeya (by norm_num) hC0 hC θ inc Φ hΦ a (fun l => dirOf (vel l)) ha
    ?_ (fun l => norm_dirOf _) hB hr R Λ hΛ s E hEm hEd hER c hc hpush htube _ _ ?_
  · -- measurability of the direction map
    have : Measurable fun v : ℝ × ℝ => dirOf v := by
      unfold dirOf
      fun_prop
    exact this.comp hvel
  · intro j hj
    have hΓ : ∀ ω ∈ {ω : α × ℝ | ω.1 ∈ Λ ∧ Φ ω ∈ E j},
        (vel ω.1).1 ^ 2 + (vel ω.1).2 ^ 2 ≤ Vmax ^ 2 := fun ω hω => hVmax _ hω.1
    have := le_pi_det inc (fun ω => vel ω.1) hvel' {ω | ω.1 ∈ Λ ∧ Φ ω ∈ E j} hΓ hη (cb j)
      (hbroad j hj)
    refine le_trans this (le_of_eq ?_)
    rfl

end

end Submission.Lib.K4NativeBaseKakeya.BroadKakeya
