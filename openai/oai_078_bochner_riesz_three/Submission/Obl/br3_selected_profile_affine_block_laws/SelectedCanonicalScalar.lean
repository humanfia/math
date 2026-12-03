/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedCanonicalScalar.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedCanonicalScalar.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedCanonicalPrefixes
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPartialCoordinate
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshBlockObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Actual scalar canonical prefixes have homogeneous original
conditional probabilities with the corresponding physical profile
increment. The other zero-depth coordinates are removed at bounded cost. -/
theorem canonical_scalar_homogeneity (hm : 0 ≤ m) {i v w h a : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v)) (ha : a ∈ Icc (0 : ℝ) 1)
    (j : Fin 4) :
    Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (A.limits.blockParentAt i v w) (A.limits.blockScalarPrefixAt i v w h a j)
      (A.physical.profile (Fin.snoc (matchedBlockRefinedDepths m i v h (Pi.single j a)) w) -
        A.physical.profile (Fin.snoc (matchedApertureDepths m i v) w)) := by
  have hdepth (k : Fin 4) : (Pi.single j a : Fin 4 → ℝ) k ∈ Icc (0 : ℝ) 1 := by
    by_cases hk : k = j
    · subst k
      simpa using ha
    · simp [Pi.single_apply, hk, Ne.symm hk]
  have Hfull := A.canonical_prefix_homogeneity hm hi hv hvw hh.le hgap hgapm (Pi.single j a) hdepth
  have hcode (l : ℕ) :
      matchedCanonicalPrefix (A.limits.precisionAt l) ((A.limits.precisionAt l) ^ h) m i v w h
        (A.limits.timeAt l) (A.limits.normalAt l)
        (A.limits.VAt l ∘ A.limits.particleAt l) (A.limits.AAt l ∘ A.limits.particleAt l)
        id (Pi.single j a) =
      partialCoordinateGrid ((A.limits.precisionAt l) ^ (h * a)) (A.limits.blockDataAt i v w h l) j := by
    funext ω k
    by_cases hk : k = j
    · subst k
      simp [matchedCanonicalPrefix, partialCoordinateGrid]
    · simp [matchedCanonicalPrefix, partialCoordinateGrid, Pi.single_apply, hk, Ne.symm hk]
  have Hmixed : Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (A.limits.blockParentAt i v w)
      (fun l => finiteGridTag (partialCoordinateGrid ((A.limits.precisionAt l) ^ (h * a))
        (A.limits.blockDataAt i v w h l) j))
      (A.physical.profile (Fin.snoc (matchedBlockRefinedDepths m i v h (Pi.single j a)) w) -
        A.physical.profile (Fin.snoc (matchedApertureDepths m i v) w)) := by
    refine homogeneous_congr_partitions _ _ _ _ _ _ (fun _ _ _ => Iff.rfl) ?_ Hfull
    intro l ω ω'
    simp only [finiteGridTag, Subtype.mk.injEq, hcode]
  have hpow : Tendsto (fun l => (A.limits.precisionAt l) ^ h) atTop (𝓝 0) :=
    A.limits.precisionAt_tendsto.rpow_const_nhds_zero hh
  have hsmall : ∀ᶠ l in atTop, (A.limits.precisionAt l) ^ h ≤ 1 / 8 :=
    (hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ hl => hl.le
  have hQ : ∀ᶠ l in atTop, ∀ ω k, |A.limits.blockDataAt i v w h l ω k| ≤ 1 := by
    filter_upwards [hsmall] with l hl
    exact matchedBlockCanonicalData_bound (A.limits.precisionAt_pos l)
      (A.limits.precisionAt_lt_one l).le (Real.rpow_pos_of_pos (A.limits.precisionAt_pos l) h)
      hl hm hi hv hvw (A.limits.timeAt l) (A.limits.normalAt l)
      (A.limits.VAt l ∘ A.limits.particleAt l) (A.limits.AAt l ∘ A.limits.particleAt l)
  exact homogeneous_partial_coordinate A.limits.precisionAt A.limits.precisionAt_pos
    A.limits.precisionAt_lt_one A.limits.precisionAt_tendsto
    (fun l => (A.limits.meshAt l).p) (fun l => (A.limits.meshAt l).nonneg)
    (fun l => (A.limits.meshAt l).prob) (A.limits.blockParentAt i v w)
    (fun l => (A.limits.precisionAt l) ^ (h * a)) (A.limits.blockDataAt i v w h) j hQ Hmixed

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
