/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockScalarProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit c67ac4257b90ac17d75fb5199f29147169897530.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockScalarProfile.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PartialCoordinateGrid
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockProfileIncrement

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

lemma matchedCanonicalPrefix_single {Ω : Type*} [Fintype Ω]
    (ε m i v w h : ℝ) (time normal : Ω → ℝ) (V A : Ω → ℂ) (j : Fin 4) :
    matchedCanonicalPrefix ε (ε ^ h) m i v w h time normal V A id (Pi.single j 1) =
      partialCoordinateGrid (ε ^ h) (matchedBlockCanonicalData ε (ε ^ h) m i v w time normal V A) j := by
  funext ω k
  by_cases hk : k = j
  · subst k
    simp only [matchedCanonicalPrefix, partialCoordinateGrid, id_eq, Pi.single_eq_same, mul_one, ite_true]
  · simp only [matchedCanonicalPrefix, partialCoordinateGrid, id_eq, Pi.single_eq_of_ne hk,
      if_neg hk, mul_zero, Real.rpow_zero, div_one]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- Each SINGLE original canonical coordinate entropy is the appropriate
physical-profile increment. The other zero-depth coordinates have only
a fixed bounded entropy cost; no independence is assumed here. -/
theorem matchedBlock_scalar_profile_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ε m i v w h : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hvw : v ≤ w) (hh : 0 ≤ h) (hsmall : ε ^ h ≤ 1 / 8) (time normal : Ω → ℝ) (j : Fin 4) :
    let base := finiteGridTag (dataDepthGrid ε (matchedApertureDepths m i v)
      (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)))
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let Q := matchedBlockCanonicalData ε (ε ^ h) m i v w time normal (V ∘ particle) (A ∘ particle)
    let single := rawObservationCode (fun ω => (⌊Q ω j / ε ^ h⌋ : ℤ))
    |conditional μ single (fun ω => (base ω, label ω)) / Real.log (1 / ε) -
      (matchedPhysicalProfile μ particle V A ε m time normal
        (Fin.snoc (matchedBlockRefinedDepths m i v h (Pi.single j 1)) w) -
        matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc (matchedApertureDepths m i v) w))| ≤
      (4 * Real.log 3 + (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ))) /
        Real.log (1 / ε) := by
  intro base label Q single
  let parent := fun ω => (base ω, label ω)
  let mixed := finiteGridTag (partialCoordinateGrid (ε ^ h) Q j)
  have hdepth (k : Fin 4) : (Pi.single j (1 : ℝ) : Fin 4 → ℝ) k ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hk : k = j
    · subst k
      simp only [Pi.single_eq_same, Set.mem_Icc, zero_le_one, le_refl, and_self]
    · simp only [Pi.single_eq_of_ne hk, Set.mem_Icc, le_refl, zero_le_one, and_self]
  have hpost := matchedBlock_prefix_matchedProfile_increment μ particle V A hε hε1 hm hi hv hvw hh
    time normal (Pi.single j 1) hdepth
  dsimp only at hpost
  rw [matchedCanonicalPrefix_single] at hpost
  have hrec := partialCoordinateGrid_recovery_entropy μ parent (ε ^ h) Q j
    (fun ω => matchedBlockCanonicalData_bound hε hε1.le (Real.rpow_pos_of_pos hε h)
      hsmall hm hi hv hvw time normal (V ∘ particle) (A ∘ particle) ω)
  have habs := abs_conditional_common_parent_le μ parent single mixed
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [hrec.2, zero_add] at habs
  have hb := habs.trans hrec.1
  have hell := Real.log_pos ((one_lt_div hε).mpr hε1)
  calc
    _ ≤ |conditional μ single parent / Real.log (1 / ε) -
        conditional μ mixed parent / Real.log (1 / ε)| +
        |conditional μ mixed parent / Real.log (1 / ε) -
          (matchedPhysicalProfile μ particle V A ε m time normal
            (Fin.snoc (matchedBlockRefinedDepths m i v h (Pi.single j 1)) w) -
            matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc (matchedApertureDepths m i v) w))| :=
      abs_sub_le _ _ _
    _ ≤ (4 * Real.log 3) / Real.log (1 / ε) +
        (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ε) := by
      rw [← sub_div, abs_div, abs_of_pos hell]
      exact add_le_add (div_le_div_of_nonneg_right hb hell.le) hpost
    _ = _ := by ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
