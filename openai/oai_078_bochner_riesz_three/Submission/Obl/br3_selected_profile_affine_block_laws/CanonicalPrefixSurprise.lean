/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/CanonicalPrefixSurprise.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CanonicalPrefixSurprise.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, commit 37ddd2fec19599754657153d7dff734bcc25bd10.
Source: Submission/Obl/br3_transport_of_cap_bounds/CanonicalPrefixSurprise.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockGridRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalSurpriseComparison

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω P A B : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- With the same parent, only recovery of the two JOINT observations
is charged in the comparison of sampled conditional surprises. -/
theorem normalized_surprise_same_parent_difference_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (parent : Ω → P) (x : Ω → A) (y : Ω → B)
    {ε : ℝ} (hell : 0 < Real.log (1 / ε)) :
    (∑ ω, p ω * |surprise ε p parent x ω - surprise ε p parent y ω|) ≤
      (conditional (tableMeasure p) (fun ω => (parent ω, x ω)) (fun ω => (parent ω, y ω)) +
        conditional (tableMeasure p) (fun ω => (parent ω, y ω)) (fun ω => (parent ω, x ω))) /
          Real.log (1 / ε) := by
  have hsame : Obs.condEnt p parent parent = 0 := by
    unfold Obs.condEnt
    rw [Obs.ent_comp_injective p parent
      (f := fun q => (q, q)) (fun a b h => congrArg Prod.fst h), sub_self]
  have h := normalized_surprise_mean_difference_le p hp parent x parent y hell
  rw [hsame, zero_add, add_zero] at h
  simpa only [conditional_tableMeasure_eq_obs p hp hp1] using h

variable [Nonempty Ω] {d : ℕ}

/-- The ACTUAL canonical symbols inherit sampled surprise limits from
their physical recordings at a uniform O(1)/log(1/epsilon) cost. In
particular, this is stronger than an entropy-only grid comparison. -/
theorem matchedBlock_prefix_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ε m i v w h : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (index : Fin d → Fin 4)
    (depth : Fin d → ℝ) (hdepth : ∀ j, depth j ∈ Set.Icc (0 : ℝ) 1) :
    let base := finiteGridTag (dataDepthGrid ε (matchedApertureDepths m i v)
      (matchedPrefixData ε m v time normal V A))
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let canonical := finiteGridTag (matchedCanonicalPrefix ε (ε ^ h) m i v w h time normal V A index depth)
    let recorded := finiteGridTag (matchedRecordedPrefix ε m i v w h time normal V A index depth)
    (∑ ω, p ω * |surprise ε p (fun q => (base q, label q)) canonical ω -
      surprise ε p (fun q => (base q, label q)) recorded ω|) ≤
        ((d : ℝ) * Real.log 7 + (d : ℝ) * Real.log 1537) / Real.log (1 / ε) := by
  intro base label canonical recorded
  haveI := tableMeasure_probability p hp hp1
  have hell : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hrec := matchedBlock_prefix_recovery_entropy (tableMeasure p) hε hε1.le
    hm hi hv hvw hh time normal V A index depth hdepth
  exact (normalized_surprise_same_parent_difference_le p hp hp1
    (fun q => (base q, label q)) canonical recorded hell).trans
      (div_le_div_of_nonneg_right (add_le_add hrec.1 hrec.2) hell.le)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
