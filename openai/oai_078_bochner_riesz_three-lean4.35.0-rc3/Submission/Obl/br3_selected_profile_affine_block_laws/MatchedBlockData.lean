/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockData.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockData.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockData.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockCoordinates

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

variable {Ω : Type*}

noncomputable def matchedBlockResidual (ε m i v : ℝ) (time normal : Ω → ℝ) (V A : Ω → ℂ)
    (ω : Ω) : Fin 4 → ℝ :=
  affineBlockResidual ε (matchedApertureDepths m i v) (matchedBlockWidths ε m i v)
    (matchedPrefixData ε m v time normal V A ω)

noncomputable def matchedBlockPreCode (ε ρ m i v : ℝ) (time normal : Ω → ℝ) (V A : Ω → ℂ)
    (ω : Ω) : Fin 4 → ℤ := blockGridIndex ρ (matchedBlockResidual ε m i v time normal V A ω)

noncomputable def matchedBlockCanonicalData (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) : Fin 4 → ℝ :=
  affineBlockCanonicalData ε ρ (ε ^ v) (ε ^ (m * v))
    (matchedApertureDepths m i v) (matchedBlockWidths ε m i v)
    (matchedPrefixData ε m v time normal V A ω)
    (matchedPrefixTimeStep ε v w (matchedLabelGrid ε m w time normal ω))
    (matchedPrefixSlopeStep ε m v w (matchedLabelGrid ε m w time normal ω))

/-- The actual rounded pre-point is bounded for EVERY sample, including
samples with zero mass. -/
lemma matchedBlockPrePoint_bound {ε ρ m i v : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 8)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    ∀ j, |ρ * (matchedBlockPreCode ε ρ m i v time normal V A ω j : ℝ)| ≤ 1 / 4 := by
  exact affineBlockResidual_round_bound hε hε1 hρ hρsmall
    (matchedApertureDepths m i v) (matchedBlockWidths ε m i v)
    (matchedPrefixData ε m v time normal V A ω)
    (matchedApertureDepths_nonneg hm hi hv) (matchedBlockWidths_lower hε m i v)

/-- The canonical post-coordinates are bounded uniformly, with no phase
norm or alphabet-size assumption. Centering inside the actual cells is
what supplies this bound. -/
lemma matchedBlockCanonicalData_bound {ε ρ m i v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 8)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    ∀ j, |matchedBlockCanonicalData ε ρ m i v w time normal V A ω j| ≤ 1 := by
  obtain ⟨hc, hr⟩ := matchedPrefixStep_bounds hε hε1 hm hv hvw time normal ω
  exact affineBlockCanonicalData_bound hε hε1 hρ hρsmall
    (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _) hc hr
    (matchedApertureDepths m i v) (matchedBlockWidths ε m i v)
    (matchedPrefixData ε m v time normal V A ω)
    (matchedApertureDepths_nonneg hm hi hv) (matchedBlockWidths_lower hε m i v)

/-- Each canonical coordinate is a genuine function of the SAME finite
pre-point code and refined label. No old raw sample is needed to decode it. -/
lemma matchedBlockCanonicalData_factors (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) :
    Function.FactorsThrough (matchedBlockCanonicalData ε ρ m i v w time normal V A)
      (fun ω => (matchedBlockPreCode ε ρ m i v time normal V A ω,
        matchedLabelGrid ε m w time normal ω)) := by
  intro ω ω' h
  obtain ⟨hp, hl⟩ := Prod.mk.inj h
  have hpoint : blockGridPoint ρ (matchedBlockResidual ε m i v time normal V A ω) =
      blockGridPoint ρ (matchedBlockResidual ε m i v time normal V A ω') := by
    funext j
    exact congrArg (fun z : ℤ => ρ * (z : ℝ)) (congrFun hp j)
  unfold matchedBlockCanonicalData affineBlockCanonicalData
  change blockShear _ _ (blockGridPoint ρ (matchedBlockResidual ε m i v time normal V A ω)) =
    blockShear _ _ (blockGridPoint ρ (matchedBlockResidual ε m i v time normal V A ω'))
  rw [hl, hpoint]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
