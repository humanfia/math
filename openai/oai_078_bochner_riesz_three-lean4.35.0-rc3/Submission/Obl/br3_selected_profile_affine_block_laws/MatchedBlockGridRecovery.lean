/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockGridRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockGridRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, commit 37ddd2fec19599754657153d7dff734bcc25bd10.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockGridRecovery.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockPhysicalGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineGridRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {d : ℕ}

/-- A finite list of actual canonical block prefixes, allowing repeated
coordinates and arbitrary real prefix depths. -/
noncomputable def matchedCanonicalPrefix (ε ρ m i v w h : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (index : Fin d → Fin 4)
    (depth : Fin d → ℝ) (ω : Ω) : Fin d → ℤ :=
  fun j => ⌊matchedBlockCanonicalData ε ρ m i v w time normal V A ω (index j) /
    ε ^ (h * depth j)⌋

/-- The corresponding physically recorded bins at the advanced label. -/
noncomputable def matchedRecordedPrefix (ε m i v w h : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (index : Fin d → Fin 4)
    (depth : Fin d → ℝ) (ω : Ω) : Fin d → ℤ :=
  fun j => ⌊matchedPrefixData ε m w time normal V A ω (index j) /
    ((2 : ℝ) ^ parameterDepthLevel ε (matchedApertureDepths m i v (index j) + h * depth j))⁻¹⌋

lemma matchedRecordedPrefix_eq (ε m i v w h : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (index : Fin d → Fin 4)
    (depth : Fin d → ℝ) (ω : Ω) (j : Fin d) :
    matchedRecordedPrefix ε m i v w h time normal V A index depth ω j =
      scalarDepthBin ε (matchedApertureDepths m i v (index j) + h * depth j)
        (matchedPrefixData ε m w time normal V A ω (index j)) := by
  simp only [matchedRecordedPrefix, scalarDepthBin, div_inv_eq_mul, mul_comm]

/-- Known coarse data and the refined matched label suffice for recovery
of every finite canonical prefix tuple from its physical tuple, and back.
The constants are uniform over the precision, cell and real prefix depths. -/
theorem matchedBlock_prefix_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ε m i v w h : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (index : Fin d → Fin 4)
    (depth : Fin d → ℝ) (hdepth : ∀ j, depth j ∈ Set.Icc (0 : ℝ) 1) :
    let base := finiteGridTag (dataDepthGrid ε (matchedApertureDepths m i v)
      (matchedPrefixData ε m v time normal V A))
    let label := finiteGridTag (matchedLabelGrid ε m w time normal)
    let canonical := finiteGridTag (matchedCanonicalPrefix ε (ε ^ h) m i v w h time normal V A index depth)
    let recorded := finiteGridTag (matchedRecordedPrefix ε m i v w h time normal V A index depth)
    conditional μ (fun ω => ((base ω, label ω), canonical ω))
        (fun ω => ((base ω, label ω), recorded ω)) ≤ (d : ℝ) * Real.log 7 ∧
      conditional μ (fun ω => ((base ω, label ω), recorded ω))
        (fun ω => ((base ω, label ω), canonical ω)) ≤ (d : ℝ) * Real.log 1537 := by
  intro base label canonical recorded
  let parent := fun ω => (base ω, label ω)
  let origin := fun q : (Finset.univ.image (dataDepthGrid ε (matchedApertureDepths m i v)
      (matchedPrefixData ε m v time normal V A))) ×
      (Finset.univ.image (matchedLabelGrid ε m w time normal)) =>
    blockShear (matchedPrefixTimeStep ε v w q.2.val) (matchedPrefixSlopeStep ε m v w q.2.val)
      (fun j => (q.1.val j : ℝ) / (2 : ℝ) ^ parameterDepthLevel ε (matchedApertureDepths m i v j))
  let x := fun ω j => matchedPrefixData ε m w time normal V A ω (index j)
  let y := fun ω j => matchedBlockCanonicalData ε (ε ^ h) m i v w time normal V A ω (index j)
  let s := fun j => ((2 : ℝ) ^
    parameterDepthLevel ε (matchedApertureDepths m i v (index j) + h * depth j))⁻¹
  let t := fun j => ε ^ (h * depth j)
  let widths := fun j => matchedBlockWidths ε m i v (index j)
  have herror (ω : Ω) (j : Fin d) :
      |y ω j - (x ω j - origin (parent ω) (index j)) / widths j| ≤ (2 : ℝ) * t j := by
    have he := matchedBlockCanonicalData_physical_error (i := i) hε hε1
      (Real.rpow_pos_of_pos hε h) hm hv hvw time normal V A ω (index j)
    exact he.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε1
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hdepth j).2 hh)) (by norm_num))
  have hmeshes (j : Fin d) := matchedBlock_prefix_meshes hε hε1 hm hi hv hh (hdepth j).1 (index j)
  have hr := affineGrid_recovery_entropy μ parent (fun q j => origin q (index j)) x y s t widths
    (fun j => inv_pos.mpr (pow_pos (by norm_num) _))
    (fun j => Real.rpow_pos_of_pos hε _) (fun j => matchedBlockWidths_pos hε _ _ _ _)
    2 256 herror (fun j => (hmeshes j).1) (fun j => (hmeshes j).2)
  exact hr

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
