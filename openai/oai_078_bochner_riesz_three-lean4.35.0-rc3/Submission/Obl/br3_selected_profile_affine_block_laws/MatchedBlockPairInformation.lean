/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockPairInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockPairInformation.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockPairInformation.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockPreProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.CanonicalPrefixSurprise

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open scoped Classical

variable {Ω J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {n : ℕ}

/-- Sampled surprises of the original pre-point and its original-frame
physical recording are close even AFTER any additional observation. -/
theorem matchedBlock_pre_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ε m i v h : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (extra : Ω → J) :
    let data := matchedPrefixData ε m v time normal V A
    let L := matchedApertureDepths m i v
    let base := finiteGridTag (dataDepthGrid ε L data)
    let pre := finiteGridTag (matchedBlockPreCode ε (ε ^ h) m i v time normal V A)
    let recorded := finiteGridTag (dataDepthGrid ε (fun j => L j + h) data)
    (∑ ω, p ω * |surprise ε p (fun q => (base q, extra q)) pre ω -
      surprise ε p (fun q => (base q, extra q)) recorded ω|) ≤
      (4 * Real.log 5 + 4 * Real.log 1025) / Real.log (1 / ε) := by
  intro data L base pre recorded
  haveI := tableMeasure_probability p hp hp1
  have hell : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hrec := matchedBlock_pre_recovery_entropy (tableMeasure p) hε hε1.le
    hm hi hv hh time normal V A extra
  exact (normalized_surprise_same_parent_difference_le p hp hp1
    (fun q => (base q, extra q)) pre recorded hell).trans
      (div_le_div_of_nonneg_right (add_le_add hrec.1 hrec.2) hell.le)

/-- The actual pre-point/refined-label information is bounded by the
mixed full-data increments of the physical profile. Affine trace equality
therefore gives the required small averaged pair divergence. -/
theorem matchedBlock_pair_information_le_profile_difference
    (μ : Measure Ω) [IsProbabilityMeasure μ] (particle : Ω → Fin n) (V A : Fin n → ℂ)
    {ε m i v w h : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (time normal : Ω → ℝ) :
    let L := matchedApertureDepths m i v
    let base := finiteGridTag (dataDepthGrid ε L (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)))
    let oldLabel := finiteGridTag (matchedLabelGrid ε m v time normal)
    let newLabel := finiteGridTag (matchedLabelGrid ε m w time normal)
    let pre := finiteGridTag (matchedBlockPreCode ε (ε ^ h) m i v time normal (V ∘ particle) (A ∘ particle))
    let increment := fun u =>
      matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc (fun j => L j + h) u) -
        matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc L u)
    information μ pre newLabel (fun ω => (base ω, oldLabel ω)) / Real.log (1 / ε) ≤
      |increment v - increment w| +
        2 * (4 * Real.log 5 + 4 * Real.log 1025 + 4 * Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ε) := by
  intro L base oldLabel newLabel pre increment
  have hlabels := matchedLabelGrid_factors hε hε1.le hm hvw time normal
  have hparent : conditional μ pre (fun ω => (newLabel ω, (base ω, oldLabel ω))) =
      conditional μ pre (fun ω => (base ω, newLabel ω)) := by
    apply le_antisymm
    · apply conditional_antitone_of_factorsThrough
      intro ω ω' h
      obtain ⟨hl, hb⟩ := Prod.mk.inj h
      exact Prod.ext (Prod.mk.inj hb).1 hl
    · apply conditional_antitone_of_factorsThrough
      intro ω ω' h
      obtain ⟨hb, hl⟩ := Prod.mk.inj h
      exact Prod.ext hl (Prod.ext hb (hlabels hl))
  have h0 := matchedBlock_pre_profile_increment (w := v) μ particle V A hε hε1
    hm hi hv le_rfl hh time normal
  have h1 := matchedBlock_pre_profile_increment (w := w) μ particle V A hε hε1
    hm hi hv hvw hh time normal
  rw [information_eq_conditional, hparent, sub_div]
  have hi0 := (abs_le.mp h0).2
  have hi1 := (abs_le.mp h1).1
  have habs := le_abs_self (increment v - increment w)
  let err := (4 * Real.log 5 + 4 * Real.log 1025 + 4 * Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ε)
  change conditional μ pre (fun ω => (base ω, oldLabel ω)) / Real.log (1 / ε) - increment v ≤ err at hi0
  change -err ≤ conditional μ pre (fun ω => (base ω, newLabel ω)) / Real.log (1 / ε) - increment w at hi1
  calc
    _ ≤ (increment v - increment w) + 2 * err := by linarith only [hi0, hi1]
    _ ≤ |increment v - increment w| + 2 * err := add_le_add habs le_rfl
    _ = _ := by dsimp only [err]; ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
