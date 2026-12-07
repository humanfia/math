-- Adapted from this LOT tree, o070/x0183 at fb27250, IntervalAction.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, IntervalAction.lean.
-- Adapted from this LOT tree, o060/x0156 at b60acfb, IntervalAction.lean.
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # An entire comparison action from the dissipation on all collars -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open Set MeasureTheory Filter
open scoped Topology Interval

/-- The interval inequalities give one additive constant for the primitive on the
entire line, giving both level bounds simultaneously on all collars. -/
theorem action_of_collar_integrals (f : ℝ → ℝ) (hf : Continuous f) {l v : ℝ}
    (cross : ∀ s ≤ 0, ∀ t ≥ 1, v-l ≤ ∫ u in s..t, f u) :
    ∃ A : ℝ → ℝ, (∀ s ≤ 0, A s ≤ l) ∧ (∀ t ≥ 1, v ≤ A t) ∧
      ∀ t, HasDerivAt A (f t) t := by
  let F := fun t : ℝ => ∫ u in (0:ℝ)..t, f u
  let D := (fun t => v - F t) '' Ici 1
  have nonempty : D.Nonempty := ⟨v-F 1,1,(by norm_num : (1:ℝ) ∈ Ici 1),rfl⟩
  have bound (s : ℝ) (hs : s ≤ 0) : l - F s ∈ upperBounds D := by
    rintro _ ⟨t,ht,rfl⟩
    have add := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 s)
      (hf.intervalIntegrable (μ := volume) s t)
    have le := cross s hs t ht
    dsimp only [F]
    linarith only [add,le]
  have bd : BddAbove D := ⟨_,bound 0 le_rfl⟩
  refine ⟨fun t => sSup D + F t,fun s hs => ?_,fun t ht => ?_,fun t => ?_⟩
  · exact (le_sub_iff_add_le.mp (csSup_le nonempty (bound s hs)))
  · have mem : v - F t ∈ D := ⟨t,ht,rfl⟩
    exact sub_le_iff_le_add.mp (le_csSup bd mem)
  · exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add (sSup D)

/-- Vanishing errors and upper semicontinuity of the available integrated action
pass both full collar bounds to one differentiable action. -/
theorem action_of_collar_limit (f : ℝ → ℝ) (hf : Continuous f) {l v : ℝ} {l' v' : ℕ → ℝ}
    (hl : Tendsto l' atTop (𝓝 l)) (hv : Tendsto v' atTop (𝓝 v))
    (upper : ∀ s ≤ 0, ∀ t ≥ 1, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      v' n - l' n ≤ (∫ u in s..t, f u) + ε) :
    ∃ A : ℝ → ℝ, (∀ s ≤ 0, A s ≤ l) ∧ (∀ t ≥ 1, v ≤ A t) ∧
      ∀ t, HasDerivAt A (f t) t := by
  apply action_of_collar_integrals f hf
  intro s hs t ht
  exact le_of_forall_pos_le_add fun ε he => le_of_tendsto (hv.sub hl) (upper s hs t ht ε he)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
