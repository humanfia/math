import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedCanonicalGroups
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPowerPrecision

/-!
Generalized from this LOT tree, o134/x0483 at 921bfed2,
SelectedCanonicalGroups.lean. The coordinate groups here come from an
arbitrary original-clock map, so the same statement treats sorted and tied clocks.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Topology Classical FiniteApertureMesh

namespace PhysicalProfile

def clockCoordinateGroup {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) : Finset (Fin 4) :=
  univ.filter (fun j => r j = i)

theorem lifted_single_eq_group {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n)
    (α : ℝ) (j : Fin 4) :
    (Pi.single i α : Fin n → ℝ) (r j) = if j ∈ clockCoordinateGroup r i then α else 0 := by
  by_cases hj : r j = i
  · simp [clockCoordinateGroup, hj]
  · simp [clockCoordinateGroup, Pi.single_apply, hj, Ne.symm hj]

end PhysicalProfile

namespace MixedSelectedMeshProfile

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)

/-- The actual selected laws homogenize every joint clock group with
its physical-profile increment, measured in block units. -/
theorem canonical_clock_group_homogeneity (hm : 0 ≤ m) {i v w h α : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v)) (hα : α ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (r : Fin 4 → Fin n) (j : Fin n) :
    Homogeneous (fun l => (A.limits.precisionAt l) ^ h) (fun l => (A.limits.meshAt l).p)
      (A.limits.blockParentAt i v w)
      (fun l => finiteGridTag (subsetSelectedGrid ((A.limits.precisionAt l) ^ (h * α))
        (A.limits.blockDataAt i v w h l) (clockCoordinateGroup r j)))
      ((A.physical.profile (Fin.snoc (matchedBlockRefinedDepths m i v h
          (fun k => (Pi.single j α : Fin n → ℝ) (r k))) w) -
        A.physical.profile (Fin.snoc (matchedApertureDepths m i v) w)) / h) := by
  let depth : Fin 4 → ℝ := fun k => (Pi.single j α : Fin n → ℝ) (r k)
  have hdepth (k : Fin 4) : depth k ∈ Icc (0 : ℝ) 1 := by
    dsimp only [depth]
    rw [lifted_single_eq_group]
    split_ifs
    · exact hα
    · exact ⟨le_rfl, zero_le_one⟩
  have Hfull := SelectedMixedMeshProfile.canonical_prefix_homogeneity A hm hi hv hvw
    hh.le hgap hgapm depth hdepth
  have hcode (l : ℕ) :
      matchedCanonicalPrefix (A.limits.precisionAt l) ((A.limits.precisionAt l) ^ h)
        m i v w h (A.limits.timeAt l) (A.limits.normalAt l)
        (A.limits.VAt l ∘ A.limits.particleAt l) (A.limits.AAt l ∘ A.limits.particleAt l)
        id depth =
      subsetMixedGrid ((A.limits.precisionAt l) ^ (h * α))
        (A.limits.blockDataAt i v w h l) (clockCoordinateGroup r j) := by
    funext ω k
    simp only [matchedCanonicalPrefix, id_eq, depth, lifted_single_eq_group, subsetMixedGrid]
    by_cases hk : k ∈ clockCoordinateGroup r j <;>
      simp only [hk, ite_true, ite_false, mul_zero, Real.rpow_zero, div_one]
  have Hmixed : Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (A.limits.blockParentAt i v w)
      (fun l => finiteGridTag (subsetMixedGrid ((A.limits.precisionAt l) ^ (h * α))
        (A.limits.blockDataAt i v w h l) (clockCoordinateGroup r j)))
      (A.physical.profile (Fin.snoc (matchedBlockRefinedDepths m i v h depth) w) -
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
  have H := homogeneous_subset_coordinate A.limits.precisionAt A.limits.precisionAt_pos
    A.limits.precisionAt_lt_one A.limits.precisionAt_tendsto
    (fun l => (A.limits.meshAt l).p) (fun l => (A.limits.meshAt l).nonneg)
    (fun l => (A.limits.meshAt l).prob) (A.limits.blockParentAt i v w)
    (fun l => (A.limits.precisionAt l) ^ (h * α)) (A.limits.blockDataAt i v w h)
    (clockCoordinateGroup r j) hQ Hmixed
  exact homogeneous_power_precision A.limits.precisionAt A.limits.precisionAt_pos
    (fun l => (A.limits.meshAt l).p) _ _ hh H

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
