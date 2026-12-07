/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedPhysicalRefinements.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedPhysicalRefinements.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedPhysicalHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalRefinementEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology PhysicalProfile MeasureTheory
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- Physical refinement surprises have exactly the increment of the
selected physical profile as their homogeneous exponent. Entropy and
sampled surprise are identified on the same original mesh laws. -/
theorem physical_refinement_homogeneity (hm : 0 ≤ m) (w : ℝ) (L L' : Fin 4 → ℝ)
    (hadm : matchedDepthAdmissible m L w) (hadm' : matchedDepthAdmissible m L' w)
    (hL : ∀ j, L j ≤ L' j) :
    Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (A.limits.physicalAt w L) (A.limits.physicalAt w L')
      (A.physical.profile (Fin.snoc L' w) - A.physical.profile (Fin.snoc L w)) := by
  have hpoint : Fin.snoc L w ∈ matchedProfileDomain m := by
    simpa only [matchedProfileDomain, Set.mem_setOf_eq, depthTimeSplit_snoc] using hadm
  have hpoint' : Fin.snoc L' w ∈ matchedProfileDomain m := by
    simpa only [matchedProfileDomain, Set.mem_setOf_eq, depthTimeSplit_snoc] using hadm'
  let Qp : Fin 1 → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m} :=
    fun _ => ⟨Fin.snoc L w, hpoint⟩
  let Qc : Fin 1 → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m} :=
    fun _ => ⟨Fin.snoc L' w, hpoint'⟩
  obtain ⟨a, _ha, H⟩ := A.physical_homogeneity hm false Qp Qc
  have Hnew : Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (A.limits.physicalAt w L) (A.limits.physicalAt w L') a := by
    refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ H
    · intro l ω ω'
      simp only [physicalParentAt, Bool.false_eq_true, ite_false, Prod.mk.injEq,
        true_and, physicalTupleAt_eq_iff_raw, DyadicShapeTimeLimits.physicalAt,
        physicalGridObservation_eq_iff_raw, Fin.forall_fin_one, Qp,
        Fin.snoc_last, Fin.snoc_castSucc]
    · intro l ω ω'
      simp only [physicalTupleAt_eq_iff_raw, DyadicShapeTimeLimits.physicalAt,
        physicalGridObservation_eq_iff_raw, Fin.forall_fin_one, Qc,
        Fin.snoc_last, Fin.snoc_castSucc]
  have hmean := homogeneous_obs_condEnt_tendsto _ _ (fun l => (A.limits.meshAt l).nonneg) _ _ Hnew
  have hfinite (l : ℕ) :
      (A.limits.meshAt l).physicalDepthProfile m (Fin.snoc L' w) -
        (A.limits.meshAt l).physicalDepthProfile m (Fin.snoc L w) =
      Obs.condEnt (A.limits.meshAt l).p (A.limits.physicalAt w L' l)
        (A.limits.physicalAt w L l) / Real.log (1 / A.limits.precisionAt l) := by
    have hh := matchedPhysicalProfile_refinement_entropy (A.limits.meshAt l).sampleMeasure
      (A.limits.particleAt l) (A.limits.VAt l) (A.limits.AAt l)
      (A.limits.precisionAt_pos l) (A.limits.precisionAt_lt_one l).le m w
      (A.limits.timeAt l) (A.limits.normalAt l) L L' hL
    simpa only [FiniteApertureMesh.physicalDepthProfile, FiniteApertureMesh.sampleMeasure,
      conditional_tableMeasure_eq_obs _ (A.limits.meshAt l).nonneg (A.limits.meshAt l).prob] using! hh
  have hg0 := A.physical.profile_tendsto.tendsto_at (a := Fin.snoc L w) hpoint
  have hg1 := A.physical.profile_tendsto.tendsto_at (a := Fin.snoc L' w) hpoint'
  have hg := (hg1.sub hg0).congr (fun l => hfinite (A.physical.index l))
  have heq : a = A.physical.profile (Fin.snoc L' w) - A.physical.profile (Fin.snoc L w) := by
    have hmseq := hmean.comp A.physical.index_strict.tendsto_atTop
    simp only [Function.comp_def, obs_condEnt_canonical] at hmseq hg
    exact tendsto_nhds_unique hmseq hg
  rwa [heq] at Hnew

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
