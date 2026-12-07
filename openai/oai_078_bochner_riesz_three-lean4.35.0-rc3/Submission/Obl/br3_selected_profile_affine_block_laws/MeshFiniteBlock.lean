/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshFiniteBlock.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshFiniteBlock.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshBlockObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteAffineObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open PhysicalProfile
open scoped Classical FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable abbrev finiteBlockAt (i v w h : ℝ) (l : ℕ) :=
  matchedFiniteBlock (R.precisionAt l) ((R.precisionAt l) ^ h) m i v w
    (R.timeAt l) (R.normalAt l) (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l)

noncomputable abbrev blockTestParentAt {N : ℕ} (i v w h : ℝ)
    (test : FiniteBlocks.BlockPrefixTest N) (l : ℕ) :=
  (R.finiteBlockAt i v w h l).prefixParent (R.physicalAt v (matchedApertureDepths m i v) l) test

noncomputable abbrev blockTestChildAt {N : ℕ} (i v w h : ℝ)
    (test : FiniteBlocks.BlockPrefixTest N) (l : ℕ) :=
  (R.finiteBlockAt i v w h l).prefixChild ((R.precisionAt l) ^ h) test

theorem blockTestParentAt_coordinate_partition (hm : 0 ≤ m) {i v w h : ℝ} (hvw : v ≤ w)
    {N : ℕ} (j : Fin 4) (k : Fin (N + 1)) (l : ℕ) (ω ω' : (R.meshAt l).Ω) :
    R.blockTestParentAt i v w h (.inl (j, k)) l ω' =
      R.blockTestParentAt i v w h (.inl (j, k)) l ω ↔
      R.blockParentAt i v w l ω' = R.blockParentAt i v w l ω :=
  matchedFiniteBlock_coordinate_parent_partition (R.precisionAt_pos l) (R.precisionAt_lt_one l).le
    hm hvw (R.timeAt l) (R.normalAt l)
      (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l) j k ω ω'

theorem blockTestParentAt_parameter_partition (i v w h : ℝ)
    {N : ℕ} (j : Fin 2) (k : Fin (N + 1)) (l : ℕ) (ω ω' : (R.meshAt l).Ω) :
    R.blockTestParentAt i v w h (.inr (j, k)) l ω' =
      R.blockTestParentAt i v w h (.inr (j, k)) l ω ↔
      R.physicalAt v (matchedApertureDepths m i v) l ω' =
        R.physicalAt v (matchedApertureDepths m i v) l ω :=
  matchedFiniteBlock_parameter_parent_partition (R.precisionAt l) ((R.precisionAt l) ^ h)
    m i v w (R.timeAt l) (R.normalAt l)
      (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l) j k ω ω' 

theorem blockTestChildAt_coordinate {N : ℕ} (i v w h : ℝ)
    (j : Fin 4) (k : Fin (N + 1)) (l : ℕ) (ω : (R.meshAt l).Ω) :
    R.blockTestChildAt i v w h (.inl (j, k)) l ω =
      (⌊R.blockDataAt i v w h l ω j /
        (R.precisionAt l) ^ (h * blockPrefixDepth N k)⌋ : ℤ) := by
  simp only [blockTestChildAt, finiteBlockAt, matchedFiniteBlock_coordinate_child,
    blockPrefixRadius, FiniteBlocks.bin, ← Real.rpow_mul (R.precisionAt_pos l).le]

theorem blockTestChildAt_time {N : ℕ} (i v w h : ℝ)
    (k : Fin (N + 1)) (l : ℕ) (ω : (R.meshAt l).Ω) :
    R.blockTestChildAt i v w h (.inr (0, k)) l ω =
      (⌊R.blockTimeParameterAt v w l ω /
        (R.precisionAt l) ^ (h * blockPrefixDepth N k)⌋ : ℤ) := by
  simp only [blockTestChildAt, finiteBlockAt, matchedFiniteBlock_time_child,
    blockPrefixRadius, FiniteBlocks.bin, ← Real.rpow_mul (R.precisionAt_pos l).le]

theorem blockTestChildAt_normal {N : ℕ} (i v w h : ℝ)
    (k : Fin (N + 1)) (l : ℕ) (ω : (R.meshAt l).Ω) :
    R.blockTestChildAt i v w h (.inr (1, k)) l ω =
      (⌊R.blockNormalParameterAt v w l ω /
        (R.precisionAt l) ^ (h * blockPrefixDepth N k)⌋ : ℤ) := by
  simp only [blockTestChildAt, finiteBlockAt, matchedFiniteBlock_normal_child,
    blockPrefixRadius, FiniteBlocks.bin, ← Real.rpow_mul (R.precisionAt_pos l).le]

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
