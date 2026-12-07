import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionGroups
import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedBlockInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set MeasureTheory PhysicalProfile
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

/-- Partition invariance with the equality deciders fixed before the
varying finite image alphabets are elaborated. -/
private theorem canonical_condEnt_congr {Ω X X' Y Y' : Type*} [Fintype Ω]
    (p : Ω → ℝ) (x : Ω → X) (x' : Ω → X') (y : Ω → Y) (y' : Ω → Y')
    (hx : ∀ ω ω', x ω' = x ω ↔ x' ω' = x' ω)
    (hy : ∀ ω ω', y ω' = y ω ↔ y' ω' = y' ω) :
    obsConditional p x y = obsConditional p x' y' := by
  unfold obsConditional
  exact Obs.condEnt_congr p x x' y y' hx hy

namespace PhysicalProfile

/-- Original conditional information between the joint coordinate groups.
The observations use their actual finite images. -/
noncomputable def clockGroupMultiInformation {Ω P : Type*} [Fintype Ω] [Fintype P]
    (p : Ω → ℝ) (parent : Ω → P) {n : ℕ} (r : Fin 4 → Fin n)
    (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) : ℝ :=
  (∑ j : Fin n, Obs.condEnt p
    (finiteGridTag (subsetSelectedGrid ρ Q (clockCoordinateGroup r j))) parent) -
    Obs.condEnt p (finiteGridTag (fun ω j => (⌊Q ω j / ρ⌋ : ℤ))) parent

end PhysicalProfile

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable def originalBlockPairInformation (i v w h : ℝ) (l : ℕ) : ℝ :=
  information (R.meshAt l).sampleMeasure
    (finiteGridTag (R.blockPreCodeAt i v h l))
    (finiteGridTag (matchedLabelGrid (R.precisionAt l) m w (R.timeAt l) (R.normalAt l)))
    (R.physicalAt v (matchedApertureDepths m i v) l)

end DyadicShapeTimeLimits

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)

/-- The averaged grouped product defect converges on the whole selected
mesh sequence, with the actual group-profile increments as its limit. -/
theorem clock_group_information_tendsto (hm : 0 ≤ m) {i v w h : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    {n : ℕ} (r : Fin 4 → Fin n) :
    Tendsto (fun l => clockGroupMultiInformation (A.limits.meshAt l).p
      (A.limits.blockParentAt i v w l) r ((A.limits.precisionAt l) ^ h)
      (A.limits.blockDataAt i v w h l) / Real.log (1 / (A.limits.precisionAt l) ^ h))
      atTop (𝓝 (((∑ j : Fin n, blockRefinementIncrement A.physical.profile m i v w h
          (fun k => (Pi.single j 1 : Fin n → ℝ) (r k))) -
        blockRefinementIncrement A.physical.profile m i v w h (fun _ => 1)) / h)) := by
  have hgroup (j : Fin n) := A.canonical_clock_group_homogeneity hm hi hv hvw hh
    hgap hgapm ⟨zero_le_one, le_rfl⟩ r j
  have hmeans (j : Fin n) :
      Tendsto (fun l => Obs.condEnt (A.limits.meshAt l).p
        (finiteGridTag (subsetSelectedGrid ((A.limits.precisionAt l) ^ h)
          (A.limits.blockDataAt i v w h l) (clockCoordinateGroup r j)))
        (A.limits.blockParentAt i v w l) / Real.log (1 / (A.limits.precisionAt l) ^ h))
        atTop (𝓝 (blockRefinementIncrement A.physical.profile m i v w h
          (fun k => (Pi.single j 1 : Fin n → ℝ) (r k)) / h)) := by
    have Hmean := homogeneous_obs_condEnt_tendsto _ _
      (fun l => (A.limits.meshAt l).nonneg) _ _ (hgroup j)
    apply Hmean.congr
    intro l
    apply congrArg (fun z : ℝ => z / Real.log (1 / (A.limits.precisionAt l) ^ h))
    simp only [obs_condEnt_canonical]
    apply canonical_condEnt_congr
    · intro ω ω'
      simp only [finiteGridTag, Subtype.mk.injEq, mul_one]
    · intro ω ω'
      rfl
  have Hfull := SelectedMixedMeshProfile.canonical_prefix_homogeneity A hm hi hv hvw hh.le
    hgap hgapm (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have Hfullρ := homogeneous_power_precision A.limits.precisionAt A.limits.precisionAt_pos
    (fun l => (A.limits.meshAt l).p) _ _ hh Hfull
  have hfull : Tendsto (fun l => Obs.condEnt (A.limits.meshAt l).p
      (finiteGridTag (fun ω j => (⌊A.limits.blockDataAt i v w h l ω j /
        (A.limits.precisionAt l) ^ h⌋ : ℤ))) (A.limits.blockParentAt i v w l) /
        Real.log (1 / (A.limits.precisionAt l) ^ h)) atTop
      (𝓝 (blockRefinementIncrement A.physical.profile m i v w h (fun _ => 1) / h)) := by
    have Hmean := homogeneous_obs_condEnt_tendsto _ _ (fun l => (A.limits.meshAt l).nonneg)
      _ _ Hfullρ
    apply Hmean.congr
    intro l
    apply congrArg (fun z : ℝ => z / Real.log (1 / (A.limits.precisionAt l) ^ h))
    simp only [obs_condEnt_canonical]
    apply canonical_condEnt_congr
    · intro ω ω'
      simp only [finiteGridTag, Subtype.mk.injEq, matchedCanonicalPrefix_full,
        DyadicShapeTimeLimits.blockDataAt]
    · intro ω ω'
      rfl
  have H := (tendsto_finsetSum univ (fun j _ => hmeans j)).sub hfull
  have heq : (∑ j : Fin n, blockRefinementIncrement A.physical.profile m i v w h
      (fun k => (Pi.single j 1 : Fin n → ℝ) (r k)) / h) -
      blockRefinementIncrement A.physical.profile m i v w h (fun _ => 1) / h =
      ((∑ j : Fin n, blockRefinementIncrement A.physical.profile m i v w h
        (fun k => (Pi.single j 1 : Fin n → ℝ) (r k))) -
        blockRefinementIncrement A.physical.profile m i v w h (fun _ => 1)) / h := by
    rw [← sum_div, ← sub_div]
  rw [heq] at H
  apply H.congr
  intro l
  simp only [clockGroupMultiInformation, sub_div, sum_div, obs_condEnt_canonical]

/-- Inward affinity cancels the original pre-point/label information.
This finite precision budget uses the exact original law, before any core. -/
theorem eventually_pair_information_le (hm : 0 ≤ m) {i v w h d : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    (hd : |blockRefinementIncrement A.physical.profile m i v v h (fun _ => 1) -
      blockRefinementIncrement A.physical.profile m i v w h (fun _ => 1)| / h < d) :
    ∀ᶠ l in atTop, A.limits.originalBlockPairInformation i v w h l ≤
      d * Real.log (1 / (A.limits.precisionAt l) ^ h) := by
  let inc := fun l u => blockRefinementIncrement ((A.limits.meshAt l).physicalDepthProfile m)
    m i v u h (fun _ => 1)
  let C : ℝ := 2 * (4 * Real.log 5 + 4 * Real.log 1025 + 4 * Real.log ((19 ^ 4 : ℕ) : ℝ))
  let upper := fun l => (|inc l v - inc l w| + C / Real.log (1 / A.limits.precisionAt l)) / h
  have hvl := SelectedMixedMeshProfile.block_full_coarse_increment_tendsto A (i := i) hm hv hh.le
  have hwl := SelectedMixedMeshProfile.block_increment_tendsto A (i := i) hm hv hvw hh.le
    hgap hgapm (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have herr : Tendsto (fun l => C / Real.log (1 / A.limits.precisionAt l))
      atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto
      A.limits.precisionAt_pos A.limits.precisionAt_tendsto)
  have hupper : Tendsto upper atTop
      (𝓝 (|blockRefinementIncrement A.physical.profile m i v v h (fun _ => 1) -
        blockRefinementIncrement A.physical.profile m i v w h (fun _ => 1)| / h)) := by
    simpa only [upper, inc, add_zero] using (((hvl.sub hwl).abs).add herr).div_const h
  filter_upwards [hupper.eventually (gt_mem_nhds hd)] with l hl
  have Hpair := matchedBlock_pair_information_le_profile_difference (A.limits.meshAt l).sampleMeasure
    (A.limits.particleAt l) (A.limits.VAt l) (A.limits.AAt l)
    (A.limits.precisionAt_pos l) (A.limits.precisionAt_lt_one l)
    hm hi hv hvw hh.le (A.limits.timeAt l) (A.limits.normalAt l)
  dsimp only at Hpair
  have hdepth : (fun j => matchedApertureDepths m i v j + h) =
      matchedBlockRefinedDepths m i v h (fun _ => 1) := by
    funext j
    simp only [matchedBlockRefinedDepths, mul_one]
  rw [hdepth] at Hpair
  have Hpair' : A.limits.originalBlockPairInformation i v w h l /
      Real.log (1 / A.limits.precisionAt l) ≤
      |inc l v - inc l w| + C / Real.log (1 / A.limits.precisionAt l) := Hpair
  have hratio : A.limits.originalBlockPairInformation i v w h l /
      Real.log (1 / (A.limits.precisionAt l) ^ h) ≤ upper l := by
    simpa only [log_inv_rpow_eq (A.limits.precisionAt_pos l), div_div, mul_comm] using
      div_le_div_of_nonneg_right Hpair' hh.le
  have hell : 0 < Real.log (1 / (A.limits.precisionAt l) ^ h) := by
    rw [log_inv_rpow_eq (A.limits.precisionAt_pos l)]
    exact mul_pos hh (Real.log_pos ((one_lt_div (A.limits.precisionAt_pos l)).mpr
      (A.limits.precisionAt_lt_one l)))
  exact (div_le_iff₀ hell).mp (hratio.trans hl.le)

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
