/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockPhysicalGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockPhysicalGeometry.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, commit 37ddd2fec19599754657153d7dff734bcc25bd10.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockPhysicalGeometry.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockData

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- The same coarse origin is transported by the actual label shear. -/
noncomputable def matchedBlockPostOrigin {Ω : Type*} (ε m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) : Fin 4 → ℝ :=
  blockShear
    (matchedPrefixTimeStep ε v w (matchedLabelGrid ε m w time normal ω))
    (matchedPrefixSlopeStep ε m v w (matchedLabelGrid ε m w time normal ω))
    (fun j => scalarDepthRepresentative ε (matchedApertureDepths m i v j)
      (matchedPrefixData ε m v time normal V A ω j))

lemma matchedBlockWidths_upper {ε : ℝ} (hε : 0 < ε) (m i v : ℝ) :
    ∀ j, matchedBlockWidths ε m i v j ≤ 128 * ε ^ (matchedApertureDepths m i v j) := by
  intro j
  have hi := Real.rpow_pos_of_pos hε i
  have hv := Real.rpow_pos_of_pos hε v
  have hmv := Real.rpow_pos_of_pos hε (m * v)
  have hlast : i + (1 + m) * v = i + v + m * v := by ring
  fin_cases j <;>
    simp [matchedApertureDepths, matchedBlockWidths, affineBlockWidths, hlast, Real.rpow_add hε] <;>
    nlinarith [mul_nonneg hi.le hv.le, mul_nonneg hi.le hmv.le,
      mul_nonneg (mul_nonneg hi.le hv.le) hmv.le]

/-- Canonical post-data and recorded post-data differ only by the error
from rounding the ONE pre-point, after the same origin has been sheared. -/
lemma matchedBlockCanonicalData_physical_error {Ω : Type*} {ε ρ m i v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hm : 0 ≤ m) (hv : 0 ≤ v) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    ∀ j, |matchedBlockCanonicalData ε ρ m i v w time normal V A ω j -
      (matchedPrefixData ε m w time normal V A ω j -
        matchedBlockPostOrigin ε m i v w time normal V A ω j) / matchedBlockWidths ε m i v j| ≤ 2 * ρ := by
  let L := matchedApertureDepths m i v
  let widths := matchedBlockWidths ε m i v
  let data := matchedPrefixData ε m v time normal V A ω
  let origin := fun j => scalarDepthRepresentative ε (L j) (data j)
  let c := matchedPrefixTimeStep ε v w (matchedLabelGrid ε m w time normal ω)
  let r := matchedPrefixSlopeStep ε m v w (matchedLabelGrid ε m w time normal ω)
  have hnorm := normalized_affineBlockShear
    (show 8 * ε ^ i ≠ 0 by positivity) (Real.rpow_pos_of_pos hε v).ne'
    (Real.rpow_pos_of_pos hε (m * v)).ne' c r (affineBlockResidual ε L widths data)
  have hcenter := centered_normalized_shear widths data origin
    (fun j => (matchedBlockWidths_pos hε m i v j).ne') c r
  have heq : blockShear (c / (4 * ε ^ v)) (r / (4 * ε ^ (m * v)))
      (affineBlockResidual ε L widths data) =
      fun j => (blockShear c r data j - blockShear c r origin j) / widths j := by
    exact hnorm.symm.trans hcenter
  obtain ⟨hc, hr⟩ := matchedPrefixStep_bounds hε hε1 hm hv hvw time normal ω
  have hround := affineBlockCanonicalData_rounding_error (ε := ε) hρ
    (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _) hc hr L widths data
  rw [heq] at hround
  intro j
  rw [matchedPrefixData_shear hε hε1 hm hvw time normal V A ω]
  exact hround j

/-- The transported origin is determined by the original coarse data
bins and the refined label. It is not an extra observation. -/
lemma matchedBlockPostOrigin_factors {Ω : Type*} (ε m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) :
    Function.FactorsThrough (matchedBlockPostOrigin ε m i v w time normal V A)
      (fun ω => (dataDepthGrid ε (matchedApertureDepths m i v)
        (matchedPrefixData ε m v time normal V A) ω,
        matchedLabelGrid ε m w time normal ω)) := by
  intro ω ω' h
  obtain ⟨hd, hl⟩ := Prod.mk.inj h
  have ho : (fun j => scalarDepthRepresentative ε (matchedApertureDepths m i v j)
      (matchedPrefixData ε m v time normal V A ω j)) =
      (fun j => scalarDepthRepresentative ε (matchedApertureDepths m i v j)
      (matchedPrefixData ε m v time normal V A ω' j)) := by
    funext j
    exact congrArg (fun z : ℤ => (z : ℝ) / (2 : ℝ) ^
      parameterDepthLevel ε (matchedApertureDepths m i v j)) (congrFun hd j)
  unfold matchedBlockPostOrigin
  rw [hl, ho]

/-- Every tested canonical prefix has a comparable recorded physical mesh.
The fixed ratio holds at arbitrary real depths in the whole block. -/
lemma matchedBlock_prefix_meshes {ε m i v h a : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (j : Fin 4) :
    let s := ((2 : ℝ) ^ parameterDepthLevel ε (matchedApertureDepths m i v j + h * a))⁻¹
    s ≤ matchedBlockWidths ε m i v j * ε ^ (h * a) ∧
      matchedBlockWidths ε m i v j * ε ^ (h * a) ≤ 256 * s := by
  intro s
  have hL := matchedApertureDepths_nonneg hm hi hv j
  have hLa : 0 ≤ matchedApertureDepths m i v j + h * a := add_nonneg hL (mul_nonneg hh ha)
  have hmesh := dyadic_width_bounds (d := matchedApertureDepths m i v j + h * a) hε hε1
  rw [max_eq_left hLa, Real.rpow_add hε] at hmesh
  have hlo := matchedBlockWidths_lower hε m i v j
  have hhi := matchedBlockWidths_upper hε m i v j
  have hp := (Real.rpow_pos_of_pos hε (h * a)).le
  have hbase := (Real.rpow_pos_of_pos hε (matchedApertureDepths m i v j)).le
  constructor
  · exact hmesh.2.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hlo, hbase]) hp)
  · have h := mul_le_mul_of_nonneg_right hhi hp
    nlinarith only [h, hmesh.1]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
