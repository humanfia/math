/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteAffineObservations.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 3ecb0ffed1b061fd6e804c9d31091d2c7ec1f42f.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteAffineObservations.lean. All previous attributions retained below.
Relocated to o134 by x0483; simp attributes are confined to files.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedFiniteBlock
import Submission.Obl.br3_selected_profile_affine_block_laws.BlockPrefixObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open scoped Classical

namespace FiniteAffineBlock

variable {Ω J : Type*} (B : FiniteAffineBlock Ω)

def prefixParent {N : ℕ} (base : Ω → J) (test : FiniteBlocks.BlockPrefixTest N) (ω : Ω) :=
  (base ω, FiniteBlocks.blockPrefixTestParent test (B.point ω, B.label ω))

noncomputable def prefixChild {N : ℕ} (ρ : ℝ) (test : FiniteBlocks.BlockPrefixTest N) (ω : Ω) : ℤ :=
  FiniteBlocks.blockPrefixTestChild ρ B.data ![B.c, B.r] test (B.point ω, B.label ω)

end FiniteAffineBlock

variable {Ω : Type*} [Fintype Ω]

noncomputable def matchedBlockBase (ε m i v : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :=
  (finiteGridTag (dataDepthGrid ε (matchedApertureDepths m i v)
    (matchedPrefixData ε m v time normal V A)) ω,
    finiteGridTag (matchedLabelGrid ε m v time normal) ω)

noncomputable def matchedBlockParent (ε m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :=
  (finiteGridTag (dataDepthGrid ε (matchedApertureDepths m i v)
    (matchedPrefixData ε m v time normal V A)) ω,
    finiteGridTag (matchedLabelGrid ε m w time normal) ω)

/-- The old label in the base is already known from the advanced label. -/
theorem matchedFiniteBlock_coordinate_parent_partition [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ε ρ m i v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) {N : ℕ}
    (j : Fin 4) (k : Fin (N + 1)) (ω ω' : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).prefixParent
      (matchedBlockBase ε m i v time normal V A) (.inl (j, k)) ω' =
    (matchedFiniteBlock ε ρ m i v w time normal V A).prefixParent
      (matchedBlockBase ε m i v time normal V A) (.inl (j, k)) ω ↔
      matchedBlockParent ε m i v w time normal V A ω' =
        matchedBlockParent ε m i v w time normal V A ω := by
  letI : Nonempty Ω := ⟨ω⟩
  have hf := matchedLabelGrid_factors hε hε1 hm hvw time normal
  simp only [FiniteAffineBlock.prefixParent, FiniteBlocks.blockPrefixTestParent, Prod.mk.injEq,
    Fin.succ_inj, matchedFiniteBlock_label_eq, matchedBlockBase, matchedBlockParent,
    finiteGridTag, Subtype.mk.injEq]
  constructor
  · rintro ⟨⟨hd, _⟩, hl⟩
    exact ⟨hd, hl⟩
  · rintro ⟨hd, hl⟩
    exact ⟨⟨hd, congrArg Subtype.val (hf (Subtype.ext hl))⟩, hl⟩

theorem matchedFiniteBlock_parameter_parent_partition (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) {N : ℕ}
    (j : Fin 2) (k : Fin (N + 1)) (ω ω' : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).prefixParent
      (matchedBlockBase ε m i v time normal V A) (.inr (j, k)) ω' =
    (matchedFiniteBlock ε ρ m i v w time normal V A).prefixParent
      (matchedBlockBase ε m i v time normal V A) (.inr (j, k)) ω ↔
      matchedBlockBase ε m i v time normal V A ω' = matchedBlockBase ε m i v time normal V A ω := by
  simp only [FiniteAffineBlock.prefixParent, FiniteBlocks.blockPrefixTestParent, Prod.mk.injEq,
    and_true]

theorem matchedFiniteBlock_coordinate_child (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) {N : ℕ}
    (j : Fin 4) (k : Fin (N + 1)) (ω : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).prefixChild ρ (.inl (j, k)) ω =
      FiniteBlocks.bin (blockPrefixRadius ρ N k)
        (matchedBlockCanonicalData ε ρ m i v w time normal V A ω j) := by
  simp only [FiniteAffineBlock.prefixChild, FiniteBlocks.blockPrefixTestChild, matchedFiniteBlock_data]

theorem matchedFiniteBlock_time_child (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) {N : ℕ}
    (k : Fin (N + 1)) (ω : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).prefixChild ρ (.inr (0, k)) ω =
      FiniteBlocks.bin (blockPrefixRadius ρ N k)
        (matchedPrefixTimeStep ε v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ v)) := by
  simp only [FiniteAffineBlock.prefixChild, FiniteBlocks.blockPrefixTestChild,
    Matrix.cons_val_zero, matchedFiniteBlock_c_label]

theorem matchedFiniteBlock_normal_child (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) {N : ℕ}
    (k : Fin (N + 1)) (ω : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).prefixChild ρ (.inr (1, k)) ω =
      FiniteBlocks.bin (blockPrefixRadius ρ N k)
        (matchedPrefixSlopeStep ε m v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ (m * v))) := by
  simp only [FiniteAffineBlock.prefixChild, FiniteBlocks.blockPrefixTestChild,
    Matrix.cons_val_one, Matrix.cons_val_zero, matchedFiniteBlock_r_label]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
