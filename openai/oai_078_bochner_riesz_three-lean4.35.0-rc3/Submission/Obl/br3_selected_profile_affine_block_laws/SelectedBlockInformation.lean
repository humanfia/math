/-
Adapted from this LOT tree, obligation o134, branch x0483, commit d842484f.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedBlockInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedPhysicalIncrementLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedFiniteInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshFiniteBlock
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPrecisionScale
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockAdmissibility

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory PhysicalProfile
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical FiniteApertureMesh

namespace PhysicalProfile

theorem matchedDepthAdmissible_add_common {m v : ℝ} {L : Fin 4 → ℝ}
    (H : matchedDepthAdmissible m L v) (a : ℝ) :
    matchedDepthAdmissible m (fun j => L j + a) v := by
  refine ⟨H.1, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
    linarith only [H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2]

theorem matchedDepthAdmissible_mono_label {m v w : ℝ} {L : Fin 4 → ℝ}
    (H : matchedDepthAdmissible m L v) (hm : 0 ≤ m) (hvw : v ≤ w) :
    matchedDepthAdmissible m L w :=
  ⟨H.1.trans hvw, H.2.1.trans hvw,
    H.2.2.1.trans (mul_le_mul_of_nonneg_left hvw hm), H.2.2.2.1.trans hvw,
    H.2.2.2.2.trans (mul_le_mul_of_nonneg_left hvw hm)⟩

noncomputable def blockRefinementIncrement (g : (Fin 5 → ℝ) → ℝ) (m i v w h : ℝ)
    (depth : Fin 4 → ℝ) : ℝ :=
  g (Fin.snoc (matchedBlockRefinedDepths m i v h depth) w) -
    g (Fin.snoc (matchedApertureDepths m i v) w)

noncomputable def blockInformationDefect4 (g : (Fin 5 → ℝ) → ℝ) (m i v w h : ℝ) : ℝ :=
  (|blockRefinementIncrement g m i v v h (fun _ => 1) -
      blockRefinementIncrement g m i v w h (fun _ => 1)| +
    (∑ j : Fin 4, blockRefinementIncrement g m i v w h (Pi.single j 1)) -
      blockRefinementIncrement g m i v w h (fun _ => 1)) / h

noncomputable def blockInformationGridCost4 : ℝ :=
  2 * (4 * Real.log 5 + 4 * Real.log 1025 + 4 * Real.log ((19 ^ 4 : ℕ) : ℝ)) +
    5 * (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)) + 16 * Real.log 3

end PhysicalProfile

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable def originalBlockInformation4 (i v w h : ℝ) (l : ℕ) : ℝ :=
  information (R.meshAt l).sampleMeasure
      (finiteGridTag (R.blockPreCodeAt i v h l))
      (finiteGridTag (matchedLabelGrid (R.precisionAt l) m w (R.timeAt l) (R.normalAt l)))
      (R.physicalAt v (matchedApertureDepths m i v) l) +
    canonicalCoordinateMultiInformation (R.meshAt l).sampleMeasure
      (R.blockParentAt i v w l) ((R.precisionAt l) ^ h) (R.blockDataAt i v w h l)

/-- Both original averaged information terms are exactly those used
by the finite indexed block-law factory, on the same actual mesh law. -/
theorem originalBlockInformation4_eq_factory (hm : 0 ≤ m) {i v w h : ℝ} (hvw : v ≤ w) (l : ℕ) :
    let B := R.finiteBlockAt i v w h l
    R.originalBlockInformation4 i v w h l =
      information (tableMeasure (R.meshAt l).p) B.point B.label
        (R.physicalAt v (matchedApertureDepths m i v) l) +
      conditionalCoordinateMultiInformation (R.meshAt l).p
        (R.physicalAt v (matchedApertureDepths m i v) l) B.point B.label
        (fun j P θ => finiteCoreCoordinateCode (FiniteBlocks.blockCoordinateBins
          ((R.precisionAt l) ^ h) B.data) j (P, θ)) := by
  intro B
  have hpair := matchedFiniteBlock_pair_information_eq (R.meshAt l).p
    (R.meshAt l).nonneg (R.meshAt l).prob (R.precisionAt l) ((R.precisionAt l) ^ h) m i v w
    (R.timeAt l) (R.normalAt l) (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l)
  have hcoord := matchedFiniteBlock_coordinate_information_eq (R.meshAt l).p
    (R.meshAt l).nonneg (R.meshAt l).prob (R.precisionAt_pos l) (R.precisionAt_lt_one l).le hm hvw
    (ρ := (R.precisionAt l) ^ h) (i := i)
    (R.timeAt l) (R.normalAt l) (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l)
  exact (congrArg₂ (fun x y : ℝ => x + y) hpair hcoord).symm

/-- A finite actual original-law information budget is bounded by the
physical mixed and coordinate defects, with one fixed grid cost. -/
theorem originalBlockInformation4_upper (hm : 0 ≤ m) {i v w h : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h) (l : ℕ)
    (hsmall : (R.precisionAt l) ^ h ≤ 1 / 8) :
    R.originalBlockInformation4 i v w h l / Real.log (1 / R.precisionAt l) ≤
      |blockRefinementIncrement ((R.meshAt l).physicalDepthProfile m) m i v v h (fun _ => 1) -
        blockRefinementIncrement ((R.meshAt l).physicalDepthProfile m) m i v w h (fun _ => 1)| +
      (∑ j : Fin 4, blockRefinementIncrement ((R.meshAt l).physicalDepthProfile m)
        m i v w h (Pi.single j 1)) -
      blockRefinementIncrement ((R.meshAt l).physicalDepthProfile m) m i v w h (fun _ => 1) +
        blockInformationGridCost4 / Real.log (1 / R.precisionAt l) := by
  let pair := information (R.meshAt l).sampleMeasure
    (finiteGridTag (R.blockPreCodeAt i v h l))
    (finiteGridTag (matchedLabelGrid (R.precisionAt l) m w (R.timeAt l) (R.normalAt l)))
    (R.physicalAt v (matchedApertureDepths m i v) l)
  let coord := canonicalCoordinateMultiInformation (R.meshAt l).sampleMeasure
    (R.blockParentAt i v w l) ((R.precisionAt l) ^ h) (R.blockDataAt i v w h l)
  let inc := fun depth u => blockRefinementIncrement ((R.meshAt l).physicalDepthProfile m)
    m i v u h depth
  let Cp := 2 * (4 * Real.log 5 + 4 * Real.log 1025 + 4 * Real.log ((19 ^ 4 : ℕ) : ℝ))
  let Cc := 5 * (4 * Real.log 7 + 4 * Real.log 1537 + 2 * Real.log ((19 ^ 4 : ℕ) : ℝ)) + 16 * Real.log 3
  have hp := matchedBlock_pair_information_le_profile_difference (R.meshAt l).sampleMeasure
    (R.particleAt l) (R.VAt l) (R.AAt l) (R.precisionAt_pos l) (R.precisionAt_lt_one l)
    hm hi hv hvw hh (R.timeAt l) (R.normalAt l)
  have hc := matchedBlock_coordinate_information_le_profile_difference (R.meshAt l).sampleMeasure
    (R.particleAt l) (R.VAt l) (R.AAt l) (R.precisionAt_pos l) (R.precisionAt_lt_one l)
    hm hi hv hvw hh hsmall (R.timeAt l) (R.normalAt l)
  have hp' : pair / Real.log (1 / R.precisionAt l) ≤
      |inc (fun _ => 1) v - inc (fun _ => 1) w| + Cp / Real.log (1 / R.precisionAt l) := by
    have hfull : (fun j => matchedApertureDepths m i v j + h) =
        matchedBlockRefinedDepths m i v h (fun _ => 1) := by
      funext j
      simp only [matchedBlockRefinedDepths, mul_one]
    dsimp only at hp
    rw [hfull] at hp
    exact hp
  have hc' : coord / Real.log (1 / R.precisionAt l) ≤
      (∑ j : Fin 4, inc (Pi.single j 1) w) - inc (fun _ => 1) w +
        Cc / Real.log (1 / R.precisionAt l) := hc
  change (pair + coord) / Real.log (1 / R.precisionAt l) ≤
    |inc (fun _ => 1) v - inc (fun _ => 1) w| + (∑ j : Fin 4, inc (Pi.single j 1) w) -
      inc (fun _ => 1) w + blockInformationGridCost4 / Real.log (1 / R.precisionAt l)
  rw [add_div]
  exact (add_le_add hp' hc').trans_eq (by dsimp only [Cp, Cc, blockInformationGridCost4]; ring)

end DyadicShapeTimeLimits

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

theorem block_increment_tendsto (hm : 0 ≤ m) {i v w h : ℝ}
    (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    (depth : Fin 4 → ℝ) (hd : ∀ j, depth j ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun l => blockRefinementIncrement ((A.limits.meshAt l).physicalDepthProfile m)
      m i v w h depth) atTop
      (𝓝 (blockRefinementIncrement A.physical.profile m i v w h depth)) := by
  apply A.physical_increment_tendsto hm w
  · exact matchedDepthAdmissible_mono_label (matchedApertureDepths_admissible hv) hm hvw
  · exact matchedBlockRefinedDepths_admissible hv hvw hh hgap hgapm depth hd
  · intro j
    exact le_add_of_nonneg_right (mul_nonneg hh (hd j).1)

theorem block_full_coarse_increment_tendsto (hm : 0 ≤ m) {i v h : ℝ}
    (hv : 0 ≤ v) (hh : 0 ≤ h) :
    Tendsto (fun l => blockRefinementIncrement ((A.limits.meshAt l).physicalDepthProfile m)
      m i v v h (fun _ => 1)) atTop
      (𝓝 (blockRefinementIncrement A.physical.profile m i v v h (fun _ => 1))) := by
  apply A.physical_increment_tendsto hm v
  · exact matchedApertureDepths_admissible hv
  · have heq : matchedBlockRefinedDepths m i v h (fun _ => 1) =
        fun j => matchedApertureDepths m i v j + h := by
      funext j
      simp only [matchedBlockRefinedDepths, mul_one]
    rw [heq]
    exact matchedDepthAdmissible_add_common (matchedApertureDepths_admissible hv) h
  · intro j
    simpa only [matchedBlockRefinedDepths, mul_one] using
      (le_add_of_nonneg_right hh : matchedApertureDepths m i v j ≤ matchedApertureDepths m i v j + h)

/-- Any strict upper bound for the actual limiting block defect is an
eventual information budget on the SAME original meshes. The outer
block length is fixed first; the inner precision is chosen afterwards. -/
theorem eventually_block_information_le (hm : 0 ≤ m) {i v w h d : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    (hd : blockInformationDefect4 A.physical.profile m i v w h < d) :
    ∀ᶠ l in atTop, A.limits.originalBlockInformation4 i v w h l ≤
      d * Real.log (1 / (A.limits.precisionAt l) ^ h) := by
  let inc := fun l depth u => blockRefinementIncrement ((A.limits.meshAt l).physicalDepthProfile m)
    m i v u h depth
  let upper := fun l => (|inc l (fun _ => 1) v - inc l (fun _ => 1) w| +
    (∑ j : Fin 4, inc l (Pi.single j 1) w) - inc l (fun _ => 1) w +
      blockInformationGridCost4 / Real.log (1 / A.limits.precisionAt l)) / h
  have hvlim := A.block_full_coarse_increment_tendsto (i := i) hm hv hh.le
  have hwlim := A.block_increment_tendsto (i := i) hm hv hvw hh.le hgap hgapm
    (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hjlim (j : Fin 4) := A.block_increment_tendsto (i := i) hm hv hvw hh.le hgap hgapm
    (Pi.single j 1) (fun k => by
      by_cases hk : k = j
      · subst k
        simp only [Pi.single_eq_same, Set.mem_Icc, zero_le_one, le_refl, and_self]
      · simp [Pi.single_apply, hk, Ne.symm hk])
  have hsum := tendsto_finsetSum univ (fun j _ => hjlim j)
  have herr : Tendsto (fun l => blockInformationGridCost4 / Real.log (1 / A.limits.precisionAt l))
      atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto
      A.limits.precisionAt_pos A.limits.precisionAt_tendsto)
  have hupper : Tendsto upper atTop
      (𝓝 (blockInformationDefect4 A.physical.profile m i v w h)) := by
    simpa only [upper, inc, blockInformationDefect4, add_zero] using
      (((((hvlim.sub hwlim).abs).add hsum).sub hwlim).add herr).div_const h
  have hpow := A.limits.precisionAt_tendsto.rpow_const_nhds_zero hh
  have hsmall := (hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono
    (fun _ h => h.le)
  filter_upwards [hsmall, hupper.eventually (gt_mem_nhds hd)] with l hl hu
  have hbound := div_le_div_of_nonneg_right
    (A.limits.originalBlockInformation4_upper hm hi hv hvw hh.le l hl) hh.le
  have hratio : A.limits.originalBlockInformation4 i v w h l /
      Real.log (1 / (A.limits.precisionAt l) ^ h) ≤ upper l := by
    simpa only [log_inverse_rpow (A.limits.precisionAt_pos l), div_div, mul_comm] using hbound
  have hell : 0 < Real.log (1 / (A.limits.precisionAt l) ^ h) := by
    rw [log_inverse_rpow (A.limits.precisionAt_pos l)]
    exact mul_pos hh (Real.log_pos ((one_lt_div (A.limits.precisionAt_pos l)).mpr
      (A.limits.precisionAt_lt_one l)))
  exact (div_le_iff₀ hell).mp (hratio.trans hu.le)

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
