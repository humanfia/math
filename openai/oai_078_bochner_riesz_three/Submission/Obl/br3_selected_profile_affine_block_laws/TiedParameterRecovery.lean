/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/TiedParameterRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/TiedParameterRecovery.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/TiedParameterRecovery.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicParameterRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.CoordinateReflections
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockParameterPrefixes
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

private theorem conditional_two_step_le {Ω A B C : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    conditional μ x z ≤ conditional μ x y + conditional μ y z := by
  calc
    _ ≤ conditional μ y z + conditional μ x (fun ω => (y ω, z ω)) :=
      conditional_triangle μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    _ ≤ conditional μ y z + conditional μ x y := by
      apply add_le_add le_rfl
      have h := conditional_monotone μ (X := x) (Y := z) (Z := y)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      rw [← conditional_comp_injective μ (X := x) (Y := fun ω => (y ω, z ω))
        Measurable.of_discrete Measurable.of_discrete Prod.swap Prod.swap_injective]
      exact h
    _ = _ := add_comm _ _

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- At m=1, the JOINT time-normal parameter is observed on one exact
dyadic block clock. It recovers the full ORIGINAL positive time-normal
label at v+h*a, including the normal's minus sign and all boundary atoms. -/
theorem tiedParameter_prefix_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (decode : P → Fin 2 → ℤ) (time normal : Ω → ℝ)
    {ε v w h a : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hadvance : v + h ≤ w)
    (hdecode : ∀ ω, decode (parent ω) = matchedLabelGrid ε 1 v time normal ω) :
    let value := matchedBlockParameterValues ε 1 v w time normal
    let theta := finiteGridTag (matchedLabelGrid (ε ^ h) 1 a (fun ω => value ω 0) (fun ω => value ω 1))
    let original := finiteGridTag (matchedLabelGrid ε 1 (v + h * a) time normal)
    conditional μ (fun ω => (parent ω, theta ω)) (fun ω => (parent ω, original ω)) ≤
        2 * (Real.log 7 + Real.log 3) ∧
      conditional μ (fun ω => (parent ω, original ω)) (fun ω => (parent ω, theta ω)) ≤
        2 * (Real.log 49 + Real.log 3) := by
  intro value theta original
  have hvw : v ≤ w := (le_add_of_nonneg_right hh).trans hadvance
  let raw := fun ω => ![time ω, normal ω]
  let sign : Fin 2 → ℝ := ![1, -1]
  let signedRaw := fun ω j => scalarDepthBin ε (v + h * a) (sign j * raw ω j)
  let signed := finiteGridTag signedRaw
  have hd (ω : Ω) (j : Fin 2) : decode (parent ω) j = scalarDepthBin ε v (raw ω j) := by
    fin_cases j
    · have hd0 := congrFun (hdecode ω) (0 : Fin 2)
      simpa [matchedLabelGrid, dataDepthGrid, raw] using hd0
    · have hd1 := congrFun (hdecode ω) (1 : Fin 2)
      simpa [matchedLabelGrid, dataDepthGrid, raw] using hd1
  have hsign (j : Fin 2) : |sign j| = 1 := by fin_cases j <;> norm_num [sign]
  have hr := dyadicParameters_prefix_recovery_entropy μ parent decode raw hε hε1 hh ha
    (fun _ => v) (fun _ => w) sign (fun _ => hv) (fun _ => hadvance) hsign hd
  have hthetaRaw : (fun ω j => scalarDepthBin (ε ^ h) a
      (scalarPrefixBlockParameter ε v w (sign j) (raw ω j))) =
      matchedLabelGrid (ε ^ h) 1 a (fun ω => value ω 0) (fun ω => value ω 1) := by
    funext ω j
    fin_cases j
    · simp [matchedLabelGrid, dataDepthGrid, sign, raw,
        matchedBlockParameterValues_time_eq hε hε1 hvw, value]
    · simp [matchedLabelGrid, dataDepthGrid, sign, raw,
        matchedBlockParameterValues_normal_eq hε hε1 (by norm_num : (0 : ℝ) ≤ 1) hvw, value]
  dsimp only at hr
  rw [hthetaRaw] at hr
  change conditional μ (fun ω => (parent ω, theta ω)) (fun ω => (parent ω, signed ω)) ≤ 2 * Real.log 7 ∧
    conditional μ (fun ω => (parent ω, signed ω)) (fun ω => (parent ω, theta ω)) ≤ 2 * Real.log 49 at hr
  let R := fun ω j => (2 : ℝ) ^ parameterDepthLevel ε (v + h * a) * raw ω j
  have hs := selectivelyNegatedGrid_recovery_entropy μ parent R {1}
  have hpos : (fun ω j => (⌊R ω j⌋ : ℤ)) = matchedLabelGrid ε 1 (v + h * a) time normal := by
    funext ω j
    fin_cases j <;> simp [R, raw, matchedLabelGrid, dataDepthGrid, scalarDepthBin]
  have hneg : (fun ω j => (⌊if j ∈ ({1} : Finset (Fin 2)) then -R ω j else R ω j⌋ : ℤ)) = signedRaw := by
    funext ω j
    fin_cases j <;> simp [R, raw, sign, signedRaw, scalarDepthBin]
  dsimp only at hs
  rw [hpos, hneg] at hs
  change conditional μ (fun ω => (parent ω, signed ω)) (fun ω => (parent ω, original ω)) ≤ 2 * Real.log 3 ∧
    conditional μ (fun ω => (parent ω, original ω)) (fun ω => (parent ω, signed ω)) ≤ 2 * Real.log 3 at hs
  constructor
  · have ht := conditional_two_step_le μ (fun ω => (parent ω, theta ω))
      (fun ω => (parent ω, signed ω)) (fun ω => (parent ω, original ω))
    linarith only [ht, hr.1, hs.1]
  · have ht := conditional_two_step_le μ (fun ω => (parent ω, original ω))
      (fun ω => (parent ω, signed ω)) (fun ω => (parent ω, theta ω))
    linarith only [ht, hs.2, hr.2]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
