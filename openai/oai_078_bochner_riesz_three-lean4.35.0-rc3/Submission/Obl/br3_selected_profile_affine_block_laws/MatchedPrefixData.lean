/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedPrefixData.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedPrefixData.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedPrefixData.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicBoxWidths
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedFrames
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarRepresentatives
import Submission.Obl.br3_selected_profile_affine_block_laws.LabelPrefixes

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory

/-- Decode the actual time endpoint from a matched prefix label. -/
noncomputable def matchedLabelTime (ρ v : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  (q 0 : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ v

/-- Decode the actual slope endpoint from the same matched label. -/
noncomputable def matchedLabelSlope (ρ m v : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  (q 1 : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ (m * v)

lemma matchedLabelTime_grid {Ω : Type*} (ρ m v : ℝ) (time normal : Ω → ℝ) (ω : Ω) :
    matchedLabelTime ρ v (matchedLabelGrid ρ m v time normal ω) =
      scalarDepthRepresentative ρ v (time ω) := rfl

lemma matchedLabelSlope_grid {Ω : Type*} (ρ m v : ℝ) (time normal : Ω → ℝ) (ω : Ω) :
    matchedLabelSlope ρ m v (matchedLabelGrid ρ m v time normal ω) =
      scalarDepthRepresentative ρ (m * v) (normal ω) := rfl

/-- The four physical observations in the common prefix frame. -/
noncomputable def matchedPrefixData {Ω : Type*} (ρ m v : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) : Fin 4 → ℝ :=
  particleFrame (scalarDepthRepresentative ρ v (time ω))
    (scalarDepthRepresentative ρ (m * v) (normal ω)) (V ω) (A ω)

/-- The shear increments are functions of the refined matched label alone. -/
noncomputable def matchedPrefixTimeStep (ρ a b : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  matchedLabelTime ρ b q - scalarDepthRepresentative ρ a (matchedLabelTime ρ b q)

noncomputable def matchedPrefixSlopeStep (ρ m a b : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  scalarDepthRepresentative ρ (m * a) (matchedLabelSlope ρ m b q) -
    matchedLabelSlope ρ m b q

lemma matchedPrefixData_shear {Ω : Type*} {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    matchedPrefixData ρ m b time normal V A ω =
      blockShear (matchedPrefixTimeStep ρ a b (matchedLabelGrid ρ m b time normal ω))
        (matchedPrefixSlopeStep ρ m a b (matchedLabelGrid ρ m b time normal ω))
        (matchedPrefixData ρ m a time normal V A ω) := by
  simp only [matchedPrefixData, matchedPrefixTimeStep, matchedPrefixSlopeStep,
    matchedLabelTime_grid, matchedLabelSlope_grid,
    scalarDepthRepresentative_nested hρ hρ1 hab,
    scalarDepthRepresentative_nested hρ hρ1 (mul_le_mul_of_nonneg_left hab hm)]
  exact particleFrame_change _ _ _ _ _ _

lemma matchedPrefixStep_bounds {Ω : Type*} {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b)
    (time normal : Ω → ℝ) (ω : Ω) :
    |matchedPrefixTimeStep ρ a b (matchedLabelGrid ρ m b time normal ω)| ≤ ρ ^ a ∧
      |matchedPrefixSlopeStep ρ m a b (matchedLabelGrid ρ m b time normal ω)| ≤
        ρ ^ (m * a) := by
  simp only [matchedPrefixTimeStep, matchedPrefixSlopeStep,
    matchedLabelTime_grid, matchedLabelSlope_grid,
    scalarDepthRepresentative_nested hρ hρ1 hab,
    scalarDepthRepresentative_nested hρ hρ1 (mul_le_mul_of_nonneg_left hab hm)]
  constructor
  · exact scalarDepthRepresentative_change_le hρ hρ1 ha hab _
  · simpa only [abs_sub_comm] using (scalarDepthRepresentative_change_le
      hρ hρ1 (mul_nonneg hm ha) (mul_le_mul_of_nonneg_left hab hm) (normal ω))

section FiniteSamples

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
/-- The actual matched data are deterministic given the exact particle
and matched prefix. The fine original time is never substituted for its
prefix in this assertion. -/
lemma matchedPrefixData_factors (ρ m v : ℝ) (particle : Ω → I) (V A : I → ℂ)
    (time normal : Ω → ℝ) :
    Function.FactorsThrough (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
      (fun ω => (particle ω, finiteGridTag (matchedLabelGrid ρ m v time normal) ω)) := by
  intro ω ω' h
  obtain ⟨hp, hq⟩ := Prod.mk.inj h
  have hq' := congrArg Subtype.val hq
  have ht : scalarDepthRepresentative ρ v (time ω) =
      scalarDepthRepresentative ρ v (time ω') := by
    exact congrArg (matchedLabelTime ρ v) hq'
  have hr : scalarDepthRepresentative ρ (m * v) (normal ω) =
      scalarDepthRepresentative ρ (m * v) (normal ω') := by
    exact congrArg (matchedLabelSlope ρ m v) hq'
  simp only [matchedPrefixData, Function.comp_apply, ht, hr, hp]

/-- Both directions of frame recovery for the actual common-prefix process.
This supplies label-coordinate continuity and data/label mixed signs. -/
theorem matchedPrefixData_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ρ m a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hab : a ≤ b) (time normal : Ω → ℝ) (V A : Ω → ℂ)
    (L : Fin 4 → ℝ)
    (hcone : L 1 - L 0 ≤ a ∧ L 2 - L 0 ≤ m * a ∧
      L 3 - L 2 ≤ a ∧ L 3 - L 1 ≤ m * a) :
    let data0 := matchedPrefixData ρ m a time normal V A
    let data1 := matchedPrefixData ρ m b time normal V A
    Submission.Lib.BR3PacketFinite.Information.conditional μ
        (finiteGridTag (dataDepthGrid ρ L data1))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data0) ω,
          finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) ∧
      Submission.Lib.BR3PacketFinite.Information.conditional μ
        (finiteGridTag (dataDepthGrid ρ L data0))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data1) ω,
          finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  intro data0 data1
  apply dataDepthGrid_frame_recovery_entropy μ
    (finiteGridTag (matchedLabelGrid ρ m b time normal))
    (fun q => matchedPrefixTimeStep ρ a b q.val)
    (fun q => matchedPrefixSlopeStep ρ m a b q.val) ρ L data0 data1
  · exact matchedPrefixData_shear hρ hρ1 hm hab time normal V A
  · intro ω
    have hcoeff := matchedPrefixStep_bounds hρ hρ1 hm ha hab time normal ω
    exact dataGridShearBound_of_admissible hρ hρ1 ha hm hcoeff.1 hcoeff.2
      L hcone.1 hcone.2.1 hcone.2.2.1 hcone.2.2.2

/-- The full observations of actual prefix frames have the data/label
mixed sign, with one uniform error that vanishes as rho tends to zero. -/
theorem matchedPrefixData_label_mixed_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b)
    (time normal : Ω → ℝ) (L L' : Fin 4 → ℝ) (hL : ∀ k, L k ≤ L' k)
    (hcone : L 1 - L 0 ≤ a ∧ L 2 - L 0 ≤ m * a ∧
      L 3 - L 2 ≤ a ∧ L 3 - L 1 ≤ m * a)
    (hcone' : L' 1 - L' 0 ≤ a ∧ L' 2 - L' 0 ≤ m * a ∧
      L' 3 - L' 2 ≤ a ∧ L' 3 - L' 1 ≤ m * a) :
    let label0 := finiteGridTag (matchedLabelGrid ρ m a time normal)
    let label1 := finiteGridTag (matchedLabelGrid ρ m b time normal)
    let data0 := matchedPrefixData ρ m a time normal (V ∘ particle) (A ∘ particle)
    let data1 := matchedPrefixData ρ m b time normal (V ∘ particle) (A ∘ particle)
    finiteObservationDepthProfile μ particle label1 ρ data1 L' -
        finiteObservationDepthProfile μ particle label1 ρ data1 L -
        finiteObservationDepthProfile μ particle label0 ρ data0 L' +
        finiteObservationDepthProfile μ particle label0 ρ data0 L ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) := by
  intro label0 label1 data0 data1
  have h := finiteDataDepthProfile_admissible_label_mixed_le μ particle label0 label1
    (fun q => matchedPrefixTimeStep ρ a b q.val)
    (fun q => matchedPrefixSlopeStep ρ m a b q.val) hρ hρ1 ha hm L L' hL data0 data1
    (matchedLabelGrid_factors hρ hρ1.le hm hab time normal)
    (matchedPrefixData_factors ρ m a particle V A time normal)
    (matchedPrefixData_shear hρ hρ1.le hm hab time normal (V ∘ particle) (A ∘ particle))
    (matchedPrefixStep_bounds hρ hρ1.le hm ha hab time normal) hcone hcone'
  simp only [finiteObservationDepthProfile_eq]
  linarith

/-- The full actual observations are submodular on the depth lattice at
fixed matched labels. This also handles grouped data refinements. -/
theorem matchedPrefixData_observation_submodular (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (m v : ℝ) (time normal : Ω → ℝ) (L M : Fin 4 → ℝ) :
    let label := finiteGridTag (matchedLabelGrid ρ m v time normal)
    let data := matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)
    finiteObservationDepthProfile μ particle label ρ data (fun k => max (L k) (M k)) -
        finiteObservationDepthProfile μ particle label ρ data L -
        finiteObservationDepthProfile μ particle label ρ data M +
        finiteObservationDepthProfile μ particle label ρ data (fun k => min (L k) (M k)) ≤ 0 := by
  intro label data
  have h := finiteDataDepthProfile_submodular μ particle label hρ hρ1 L M data
    (matchedPrefixData_factors ρ m v particle V A time normal)
  simp only [finiteObservationDepthProfile_eq]
  linarith

end FiniteSamples

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
