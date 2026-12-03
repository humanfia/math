/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockPreProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockPreProfile.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockPreProfile.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockPreRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockProfileIncrement

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section FrameComparison

variable {Ω F G B C T : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
  [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]

/-- Fine and coarse frame replacements each charge only their actual
recovery costs conditional on the common label. -/
theorem abs_conditional_frame_refinement_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → F) (g : Ω → G) (b : Ω → B) (c : Ω → C) (label : Ω → T) :
    |conditional μ f (fun ω => (b ω, label ω)) - conditional μ g (fun ω => (c ω, label ω))| ≤
      conditional μ f (fun ω => (g ω, label ω)) + conditional μ g (fun ω => (f ω, label ω)) +
        (conditional μ c (fun ω => (b ω, label ω)) + conditional μ b (fun ω => (c ω, label ω))) := by
  let parent := fun ω => (b ω, label ω)
  have hfg := abs_conditional_common_parent_le μ parent f g
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hf : conditional μ (fun ω => (parent ω, f ω)) (fun ω => (parent ω, g ω)) ≤
      conditional μ f (fun ω => (g ω, label ω)) := by
    rw [conditional_joint_common_parent_eq μ parent f g
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete]
    apply conditional_antitone_of_factorsThrough
    intro ω ω' h
    obtain ⟨hp, hg⟩ := Prod.mk.inj h
    exact Prod.ext hg (Prod.mk.inj hp).2
  have hg : conditional μ (fun ω => (parent ω, g ω)) (fun ω => (parent ω, f ω)) ≤
      conditional μ g (fun ω => (f ω, label ω)) := by
    rw [conditional_joint_common_parent_eq μ parent g f
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete]
    apply conditional_antitone_of_factorsThrough
    intro ω ω' h
    obtain ⟨hp, hf⟩ := Prod.mk.inj h
    exact Prod.ext hf (Prod.mk.inj hp).2
  have hbc := abs_conditional_change_parent_le μ g parent (fun ω => (c ω, label ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [conditional_retain_common_eq μ label c b
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
    conditional_retain_common_eq μ label b c
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete] at hbc
  exact (abs_sub_le _ (conditional μ g parent) _).trans
    (add_le_add (hfg.trans (add_le_add hf hg)) hbc)

end FrameComparison

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- The ORIGINAL rounded pre-point entropy, with any later matched label
revealed, is the uniform full-data increment of the physical profile at
that label. All errors are bounded independently of the alphabets. -/
theorem matchedBlock_pre_profile_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ε m i v w h : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hvw : v ≤ w) (hh : 0 ≤ h) (time normal : Ω → ℝ) :
    let data0 := matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)
    let L := matchedApertureDepths m i v
    let base := finiteGridTag (dataDepthGrid ε L data0)
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let pre := finiteGridTag (matchedBlockPreCode ε (ε ^ h) m i v time normal (V ∘ particle) (A ∘ particle))
    |conditional μ pre (fun ω => (base ω, label ω)) / Real.log (1 / ε) -
      (matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc (fun j => L j + h) w) -
        matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc L w))| ≤
      (4 * Real.log 5 + 4 * Real.log 1025 + 4 * Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ε) := by
  intro data0 L base label pre
  let data1 := matchedPrefixData ε m w time normal (V ∘ particle) (A ∘ particle)
  let fine0 := finiteGridTag (dataDepthGrid ε (fun j => L j + h) data0)
  let fine1 := finiteGridTag (dataDepthGrid ε (fun j => L j + h) data1)
  let base1 := finiteGridTag (dataDepthGrid ε L data1)
  have hpre := matchedBlock_pre_recovery_entropy μ hε hε1.le hm hi hv hh
    time normal (V ∘ particle) (A ∘ particle) label
  have hprecost : |conditional μ pre (fun ω => (base ω, label ω)) -
      conditional μ fine0 (fun ω => (base ω, label ω))| ≤ 4 * Real.log 5 + 4 * Real.log 1025 :=
    (abs_conditional_common_parent_le μ (fun ω => (base ω, label ω)) pre fine0
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete).trans
        (add_le_add hpre.1 hpre.2)
  have hcone (a : ℝ) : (L 1 + a) - (L 0 + a) ≤ v ∧
      (L 2 + a) - (L 0 + a) ≤ m * v ∧
      (L 3 + a) - (L 2 + a) ≤ v ∧ (L 3 + a) - (L 1 + a) ≤ m * v := by
    change (i + v + a) - (i + a) ≤ v ∧ (i + m * v + a) - (i + a) ≤ m * v ∧
      (i + (1 + m) * v + a) - (i + m * v + a) ≤ v ∧
      (i + (1 + m) * v + a) - (i + v + a) ≤ m * v
    constructor
    · linarith only []
    constructor
    · linarith only []
    constructor <;> nlinarith only []
  have hcoarse := matchedPrefixData_recovery_entropy μ hε hε1.le hm hv hvw
    time normal (V ∘ particle) (A ∘ particle) L (by simpa only [add_zero] using hcone 0)
  have hfine := matchedPrefixData_recovery_entropy μ hε hε1.le hm hv hvw
    time normal (V ∘ particle) (A ∘ particle) (fun j => L j + h) (hcone h)
  have hframe := abs_conditional_frame_refinement_le μ fine0 fine1 base base1 label
  have hframecost : |conditional μ fine0 (fun ω => (base ω, label ω)) -
      conditional μ fine1 (fun ω => (base1 ω, label ω))| ≤ 4 * Real.log ((19 ^ 4 : ℕ) : ℝ) := by
    exact hframe.trans ((add_le_add (add_le_add hfine.2 hfine.1)
      (add_le_add hcoarse.1 hcoarse.2)).trans_eq (by ring))
  have hinc := finiteObservationDepthProfile_refinement_entropy μ particle label hε hε1.le L
    (fun j => L j + h) (fun _ => le_add_of_nonneg_right hh) data1
    (matchedPrefixData_factors ε m w particle V A time normal)
  rw [matchedPhysicalProfile_snoc, matchedPhysicalProfile_snoc, hinc,
    ← sub_div, abs_div, abs_of_pos (Real.log_pos ((one_lt_div hε).mpr hε1))]
  apply div_le_div_of_nonneg_right _ (Real.log_pos ((one_lt_div hε).mpr hε1)).le
  exact (abs_sub_le _ (conditional μ fine0 (fun ω => (base ω, label ω))) _).trans
    ((add_le_add hprecost hframecost).trans_eq (by ring))

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
