/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockProfileIncrement.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockProfileIncrement.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockProfileIncrement.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockGridRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalEntropyIncrements

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

def matchedBlockRefinedDepths (m i v h : ℝ) (depth : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j => matchedApertureDepths m i v j + h * depth j

lemma matchedRecordedPrefix_all {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ε m i v w h : ℝ) (time normal : Ω → ℝ) (V A : Ω → ℂ) (depth : Fin 4 → ℝ) :
    matchedRecordedPrefix ε m i v w h time normal V A id depth =
      dataDepthGrid ε (matchedBlockRefinedDepths m i v h depth)
        (matchedPrefixData ε m w time normal V A) := by
  funext ω j
  exact matchedRecordedPrefix_eq ε m i v w h time normal V A id depth ω j

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

lemma matchedPhysicalProfile_snoc (μ : Measure Ω) (particle : Ω → Fin n)
    (V A : Fin n → ℂ) (ε m : ℝ) (time normal : Ω → ℝ) (L : Fin 4 → ℝ) (w : ℝ) :
    matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc L w) =
      finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ε m w time normal)) ε
        (matchedPrefixData ε m w time normal (V ∘ particle) (A ∘ particle)) L := by
  unfold matchedPhysicalProfile finiteClockProfile
  rw [depthTimeSplit_snoc]

/-- Each actual canonical four-coordinate prefix entropy is the physical
profile increment at the advanced label, up to a uniform bounded grid
cost. The base is the ORIGINAL coarse frame, retained throughout. -/
theorem matchedBlock_prefix_profile_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ε m i v w h : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hvw : v ≤ w) (hh : 0 ≤ h) (time normal : Ω → ℝ)
    (depth : Fin 4 → ℝ) (hdepth : ∀ j, depth j ∈ Set.Icc (0 : ℝ) 1) :
    let data0 := matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)
    let data1 := matchedPrefixData ε m w time normal (V ∘ particle) (A ∘ particle)
    let L := matchedApertureDepths m i v
    let L' := matchedBlockRefinedDepths m i v h depth
    let base := finiteGridTag (dataDepthGrid ε L data0)
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let canonical := finiteGridTag (matchedCanonicalPrefix ε (ε ^ h) m i v w h
      time normal (V ∘ particle) (A ∘ particle) id depth)
    |conditional μ canonical (fun ω => (base ω, label ω)) / Real.log (1 / ε) -
      (finiteObservationDepthProfile μ particle label ε data1 L' -
        finiteObservationDepthProfile μ particle label ε data1 L)| ≤
      (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)) /
        Real.log (1 / ε) := by
  intro data0 data1 L L' base label canonical
  let recorded := finiteGridTag (dataDepthGrid ε L' data1)
  let base1 := finiteGridTag (dataDepthGrid ε L data1)
  have hrec := matchedBlock_prefix_recovery_entropy μ hε hε1.le hm hi hv hvw hh
    time normal (V ∘ particle) (A ∘ particle) id depth hdepth
  dsimp only at hrec
  rw [matchedRecordedPrefix_all] at hrec
  have hcanon := abs_conditional_common_parent_le μ (fun ω => (base ω, label ω))
    canonical recorded Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hcanon' : |conditional μ canonical (fun ω => (base ω, label ω)) -
      conditional μ recorded (fun ω => (base ω, label ω))| ≤
      4 * Real.log 7 + 4 * Real.log 1537 := hcanon.trans (add_le_add hrec.1 hrec.2)
  have hcone : L 1 - L 0 ≤ v ∧ L 2 - L 0 ≤ m * v ∧
      L 3 - L 2 ≤ v ∧ L 3 - L 1 ≤ m * v := by
    change (i + v) - i ≤ v ∧ (i + m * v) - i ≤ m * v ∧
      (i + (1 + m) * v) - (i + m * v) ≤ v ∧ (i + (1 + m) * v) - (i + v) ≤ m * v
    constructor
    · linarith only []
    constructor
    · linarith only []
    constructor <;> nlinarith only []
  have hframes := matchedPrefixData_recovery_entropy μ hε hε1.le hm hv hvw
    time normal (V ∘ particle) (A ∘ particle) L hcone
  have hbase1 : conditional μ (fun ω => (base1 ω, label ω))
      (fun ω => (base ω, label ω)) ≤ Real.log ((19 ^ 4 : ℕ) : ℝ) := by
    rw [conditional_retain_common_eq μ label base1 base
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete]
    exact hframes.1
  have hbase0 : conditional μ (fun ω => (base ω, label ω))
      (fun ω => (base1 ω, label ω)) ≤ Real.log ((19 ^ 4 : ℕ) : ℝ) := by
    rw [conditional_retain_common_eq μ label base base1
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete]
    exact hframes.2
  have hparent := abs_conditional_change_parent_le μ recorded
    (fun ω => (base ω, label ω)) (fun ω => (base1 ω, label ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hparent' : |conditional μ recorded (fun ω => (base ω, label ω)) -
      conditional μ recorded (fun ω => (base1 ω, label ω))| ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) := by
    exact hparent.trans ((add_le_add hbase1 hbase0).trans_eq (by ring))
  have hL' (j : Fin 4) : L j ≤ L' j := by
    change L j ≤ L j + h * depth j
    exact le_add_of_nonneg_right (mul_nonneg hh (hdepth j).1)
  have hinc := finiteObservationDepthProfile_refinement_entropy μ particle label hε hε1.le L L' hL' data1
    (matchedPrefixData_factors ε m w particle V A time normal)
  rw [hinc, ← sub_div, abs_div, abs_of_pos (Real.log_pos ((one_lt_div hε).mpr hε1))]
  apply div_le_div_of_nonneg_right _ (Real.log_pos ((one_lt_div hε).mpr hε1)).le
  exact (abs_sub_le _ (conditional μ recorded (fun ω => (base ω, label ω))) _).trans
    ((add_le_add hcanon' hparent').trans_eq (by ring))

/-- The same finite identity, written directly in the physical profile
whose limit is used in the characteristic-plane trace. -/
theorem matchedBlock_prefix_matchedProfile_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ε m i v w h : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hvw : v ≤ w) (hh : 0 ≤ h) (time normal : Ω → ℝ)
    (depth : Fin 4 → ℝ) (hdepth : ∀ j, depth j ∈ Set.Icc (0 : ℝ) 1) :
    let base := finiteGridTag (dataDepthGrid ε (matchedApertureDepths m i v)
      (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)))
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let canonical := finiteGridTag (matchedCanonicalPrefix ε (ε ^ h) m i v w h
      time normal (V ∘ particle) (A ∘ particle) id depth)
    |conditional μ canonical (fun ω => (base ω, label ω)) / Real.log (1 / ε) -
      (matchedPhysicalProfile μ particle V A ε m time normal
          (Fin.snoc (matchedBlockRefinedDepths m i v h depth) w) -
        matchedPhysicalProfile μ particle V A ε m time normal
          (Fin.snoc (matchedApertureDepths m i v) w))| ≤
      (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)) /
        Real.log (1 / ε) := by
  have hfinite := matchedBlock_prefix_profile_increment μ particle V A hε hε1 hm hi hv hvw hh
    time normal depth hdepth
  simpa only [matchedPhysicalProfile_snoc] using hfinite

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
