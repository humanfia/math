/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockCoordinates.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockCoordinates.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockCoordinates.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AffineBlockCoordinates
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridObservation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- The physical matched box, with fixed coordinate factors that make
all normalized pre-coordinates and both label increments small. -/
noncomputable def matchedBlockWidths (ε m i v : ℝ) : Fin 4 → ℝ :=
  affineBlockWidths (8 * ε ^ i) (ε ^ v) (ε ^ (m * v))

lemma matchedApertureDepths_nonneg {m i v : ℝ} (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) :
    ∀ j, 0 ≤ matchedApertureDepths m i v j := by
  intro j
  fin_cases j <;> simp [matchedApertureDepths] <;> positivity

lemma matchedBlockWidths_lower {ε : ℝ} (hε : 0 < ε) (m i v : ℝ) :
    ∀ j, 8 * ε ^ (matchedApertureDepths m i v j) ≤ matchedBlockWidths ε m i v j := by
  intro j
  have hi := Real.rpow_pos_of_pos hε i
  have hv := Real.rpow_pos_of_pos hε v
  have hmv := Real.rpow_pos_of_pos hε (m * v)
  have hlast : i + (1 + m) * v = i + v + m * v := by ring
  fin_cases j <;>
    simp [matchedApertureDepths, matchedBlockWidths, affineBlockWidths, hlast, Real.rpow_add hε] <;>
    nlinarith [mul_nonneg hi.le hv.le, mul_nonneg hi.le hmv.le,
      mul_nonneg (mul_nonneg hi.le hv.le) hmv.le]

lemma matchedBlockWidths_pos {ε : ℝ} (hε : 0 < ε) (m i v : ℝ) :
    ∀ j, 0 < matchedBlockWidths ε m i v j :=
  affineBlockWidths_pos (by positivity) (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _)

/-- Every actual refined matched label gives bounded block parameters,
without a condition on the size or entropy of its original alphabet. -/
lemma matchedBlockLabel_bounds {Ω : Type*} {ε m v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hv : 0 ≤ v) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (ω : Ω) :
    |matchedPrefixTimeStep ε v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ v)| ≤ 1 / 4 ∧
      |matchedPrefixSlopeStep ε m v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ (m * v))| ≤ 1 / 4 := by
  obtain ⟨hc, hr⟩ := matchedPrefixStep_bounds hε hε1 hm hv hvw time normal ω
  exact affineBlock_label_bound (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _) hc hr

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
