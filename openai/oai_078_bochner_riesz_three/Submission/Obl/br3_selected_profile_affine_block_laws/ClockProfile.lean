/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ClockProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ClockProfile.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/ClockProfile.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DataCompactness
import Submission.Obl.br3_selected_profile_affine_block_laws.LabelContinuity
import Submission.Obl.br3_selected_profile_affine_block_laws.JointModulus

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

/-- The actual finite full observation at all four data depths and the
common matched time/orientation label clock. -/
noncomputable def finiteClockProfile {Ω I : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) (particle : Ω → I) (ρ m : ℝ) (time normal : Ω → ℝ)
    (data : ℝ → Ω → Fin 4 → ℝ) (z : Fin 5 → ℝ) : ℝ :=
  finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m (depthTimeSplit z).2 time normal)) ρ
    (data (depthTimeSplit z).2) (depthTimeSplit z).1

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Actual finite matched observations have one dimension-only modulus
on every domain where the two physical frame recoveries hold. -/
lemma finiteClockProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ m K : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m)
    (time normal : Ω → ℝ) (data : ℝ → Ω → Fin 4 → ℝ)
    (S : Set ((Fin 4 → ℝ) × ℝ))
    (hrec : ∀ L a b, (L, a) ∈ S → a ≤ b →
      conditional μ (finiteGridTag (dataDepthGrid ρ L (data a)))
          (fun ω => (finiteGridTag (dataDepthGrid ρ L (data b)) ω,
            finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ K ∧
        conditional μ (finiteGridTag (dataDepthGrid ρ L (data b)))
          (fun ω => (finiteGridTag (dataDepthGrid ρ L (data a)) ω,
            finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ K)
    (x y : Fin 5 → ℝ) (hx : depthTimeSplit x ∈ S) (hy : depthTimeSplit y ∈ S) :
    |finiteClockProfile μ particle ρ m time normal data x -
        finiteClockProfile μ particle ρ m time normal data y| ≤
      (5 + m) * dist x y + (6 * Real.log 2 + K) / Real.log (1 / ρ) := by
  let F (L : Fin 4 → ℝ) (v : ℝ) := finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m v time normal)) ρ (data v) L
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdata (v : ℝ) (L L' : Fin 4 → ℝ) :
      |F L v - F L' v| ≤ 4 * dist L L' + 4 * (Real.log 2 / Real.log (1 / ρ)) := by
    simpa only [Nat.cast_ofNat] using finiteObservationDepthProfile_modulus μ particle
      (finiteGridTag (matchedLabelGrid ρ m v time normal)) hρ hρ1 (data v) L L'
  have hlabel (L : Fin 4 → ℝ) (a b : ℝ) (hS : (L, a) ∈ S) (hab : a ≤ b) :
      -((2 * Real.log 2 + K) / Real.log (1 / ρ)) ≤ F L b - F L a ∧
        F L b - F L a ≤ (1 + m) * (b - a) +
          (2 * Real.log 2 + K) / Real.log (1 / ρ) := by
    have hh := finiteObservationDepthProfile_label_increment μ particle hρ hρ1 hm hab
      time normal (data a) (data b) L (hrec L a b hS hab).1 (hrec L a b hS hab).2
    refine ⟨?_, hh.2⟩
    have hs : 0 ≤ (2 * Real.log 2) / Real.log (1 / ρ) :=
      div_nonneg (by positivity) hℓ.le
    rw [add_div]
    have hlower : -K / Real.log (1 / ρ) ≤ F L b - F L a := hh.1
    rw [neg_div] at hlower
    linarith only [hlower, hs]
  have hh := joint_profile_modulus F S (by linarith : 0 ≤ 1 + m) hdata hlabel
    (depthTimeSplit x) (depthTimeSplit y) hx hy
  have hconst : (4 : ℝ) + (1 + m) = 5 + m := by ring
  have herr : 4 * (Real.log 2 / Real.log (1 / ρ)) +
      (2 * Real.log 2 + K) / Real.log (1 / ρ) =
        (6 * Real.log 2 + K) / Real.log (1 / ρ) := by
    field_simp [hℓ.ne'] <;> ring
  rw [Nat.cast_ofNat, hconst, add_assoc, herr] at hh
  change |finiteClockProfile μ particle ρ m time normal data x -
    finiteClockProfile μ particle ρ m time normal data y| ≤ _ at hh
  have hd := mul_le_mul_of_nonneg_left (depthTimeSplit_dist_le x y)
    (by linarith : 0 ≤ 5 + m)
  linarith

end

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
