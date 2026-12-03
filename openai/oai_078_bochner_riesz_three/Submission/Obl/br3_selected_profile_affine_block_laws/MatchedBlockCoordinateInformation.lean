/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockCoordinateInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit c67ac4257b90ac17d75fb5199f29147169897530.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockCoordinateInformation.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CanonicalCoordinateInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockScalarProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

lemma matchedCanonicalPrefix_full {Ω : Type*} [Fintype Ω]
    (ε m i v w h : ℝ) (time normal : Ω → ℝ) (V A : Ω → ℂ) :
    matchedCanonicalPrefix ε (ε ^ h) m i v w h time normal V A id (fun _ => 1) =
      fun ω j => (⌊matchedBlockCanonicalData ε (ε ^ h) m i v w time normal V A ω j / ε ^ h⌋ : ℤ) := by
  funext ω j
  simp only [matchedCanonicalPrefix, id_eq, mul_one]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- The second ACTUAL averaged divergence is bounded by the difference
between scalar and joint physical-profile increments. An inward affine
trace cancels this difference, with only a fixed grid entropy error. -/
theorem matchedBlock_coordinate_information_le_profile_difference
    (μ : Measure Ω) [IsProbabilityMeasure μ] (particle : Ω → Fin n) (V A : Fin n → ℂ)
    {ε m i v w h : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (hsmall : ε ^ h ≤ 1 / 8) (time normal : Ω → ℝ) :
    let L := matchedApertureDepths m i v
    let base := finiteGridTag (dataDepthGrid ε L (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)))
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let Q := matchedBlockCanonicalData ε (ε ^ h) m i v w time normal (V ∘ particle) (A ∘ particle)
    let increment := fun depth =>
      matchedPhysicalProfile μ particle V A ε m time normal
          (Fin.snoc (matchedBlockRefinedDepths m i v h depth) w) -
        matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc L w)
    canonicalCoordinateMultiInformation μ (fun ω => (base ω, label ω)) (ε ^ h) Q / Real.log (1 / ε) ≤
      (∑ j : Fin 4, increment (Pi.single j 1)) - increment (fun _ => 1) +
        (5 * (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)) + 16 * Real.log 3) /
          Real.log (1 / ε) := by
  intro L base label Q increment
  let parent := fun ω => (base ω, label ω)
  let C := 4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)
  let S := fun j => conditional μ (rawObservationCode (fun ω => (⌊Q ω j / ε ^ h⌋ : ℤ))) parent
  let H := conditional μ (finiteGridTag (fun ω j => (⌊Q ω j / ε ^ h⌋ : ℤ))) parent
  have hscalar (j : Fin 4) := matchedBlock_scalar_profile_increment μ particle V A
    hε hε1 hm hi hv hvw hh hsmall time normal j
  have hsum : (∑ j, S j / Real.log (1 / ε)) ≤
      (∑ j, increment (Pi.single j 1)) + 4 * ((4 * Real.log 3 + C) / Real.log (1 / ε)) := by
    calc
      _ ≤ ∑ j, (increment (Pi.single j 1) + (4 * Real.log 3 + C) / Real.log (1 / ε)) := by
        apply sum_le_sum
        intro j _
        have hj := (abs_le.mp (hscalar j)).2
        change S j / Real.log (1 / ε) - increment (Pi.single j 1) ≤
          (4 * Real.log 3 + C) / Real.log (1 / ε) at hj
        linarith only [hj]
      _ = _ := by simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hfull := matchedBlock_prefix_matchedProfile_increment μ particle V A
    hε hε1 hm hi hv hvw hh time normal (fun _ => 1) (fun _ => ⟨zero_le_one, le_refl _⟩)
  dsimp only at hfull
  rw [matchedCanonicalPrefix_full] at hfull
  have hlow := (abs_le.mp hfull).1
  change -(C / Real.log (1 / ε)) ≤ H / Real.log (1 / ε) - increment (fun _ => 1) at hlow
  rw [canonicalCoordinateMultiInformation_eq, sub_div, sum_div]
  calc
    _ ≤ (∑ j, increment (Pi.single j 1)) - increment (fun _ => 1) +
        4 * ((4 * Real.log 3 + C) / Real.log (1 / ε)) + C / Real.log (1 / ε) := by
      change (∑ j, S j / Real.log (1 / ε)) - H / Real.log (1 / ε) ≤ _
      linarith only [hsum, hlow]
    _ = _ := by dsimp only [C]; ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
