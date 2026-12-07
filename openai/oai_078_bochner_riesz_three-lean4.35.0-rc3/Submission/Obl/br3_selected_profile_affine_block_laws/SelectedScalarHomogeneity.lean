/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedScalarHomogeneity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedScalarHomogeneity.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedMixedMeshProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshScalarHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalProcess
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousEntropyBridge

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- Every real scalar test on the actual selected mesh has the exponent
fixed by the INITIAL mixed profile. The normal is the mesh's original
unit-chart slope; no new partition or limit is selected here. -/
theorem scalar_homogeneity (hm : 0 ≤ m) {kp : ℕ} (flag kind : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (d : ℝ) :
    ∃ a : ℝ,
      Tendsto (realScalarCenters A.depths A.depths_dense A.scalarDepths A.scalar_dense
        A.selection.profile flag kind Qp d) atTop (𝓝 a) ∧
      Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
        (fun l => physicalParentAt (A.limits.precisionAt l) m flag (fun j => (Qp j).val)
          (A.limits.timeAt l) (A.limits.normalAt l) (A.limits.particleAt l)
          (A.limits.VAt l) (A.limits.AAt l))
        (fun l => scalarGridObservation (A.limits.precisionAt l) d
          (if kind then A.limits.normalAt l else A.limits.timeAt l)) a := by
  obtain ⟨a, ha, hall⟩ := exists_mesh_real_scalar_profiles A.initial (criticalNormal A.initial)
    A.depths A.depths_dense A.scalarDepths A.scalar_dense A.selection hm flag kind Qp d
  have hh := hall A.meshes A.limits.shape.index A.limits.shape.index_strict
    (fun _ => 1) (fun l => (A.limits.meshAt l).p)
    (fun _ => zero_lt_one) (fun l => (A.limits.meshAt l).nonneg)
    (fun l => (A.limits.meshAt l).prob)
    (by simpa only [Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    (fun l ω => by simp only [one_mul, le_refl])
  have hnormalFun (l : ℕ) : A.limits.normalAt l =
      fun ω => criticalNormal A.initial
        (A.selection.index (A.meshes.index (A.limits.shape.index l)))
        ((A.limits.meshAt l).source ω).2 := by
    funext ω
    change (A.meshes.mesh (A.limits.shape.index l)).originalSlope ω = _
    rw [A.meshes.originalSlope_eq_input]
    rfl
  have hρ (l : ℕ) : A.limits.precisionAt l =
      A.initial.seq.ρ (A.selection.index (A.meshes.index (A.limits.shape.index l))) := rfl
  have hV (l : ℕ) : A.limits.VAt l =
      (A.initial.seq.data (A.selection.index (A.meshes.index (A.limits.shape.index l)))).V :=
    (A.selection.seq_original_fields _).2.2.1
  have hA (l : ℕ) : A.limits.AAt l =
      (A.initial.seq.data (A.selection.index (A.meshes.index (A.limits.shape.index l)))).A₀ :=
    (A.selection.seq_original_fields _).2.2.2.1
  have hc (l : ℕ) : A.limits.timeAt l = fun ω =>
      (A.initial.seq.data (A.selection.index (A.meshes.index (A.limits.shape.index l)))).c
        ((A.limits.meshAt l).source ω).2 := by
    funext ω
    exact congrFun (A.selection.seq_original_fields _).2.2.2.2.1 _
  refine ⟨a, ha, homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ hh⟩
  · intro l ω ω'
    simp only [physicalParentAt, Prod.mk.injEq, physicalTupleAt_eq_iff_raw,
      hρ, hV, hA, hc]
    rw [hnormalFun l]
  · intro l ω ω'
    simp only [scalarGridObservation_eq_iff, Function.comp_apply]
    cases kind <;> simp only [Bool.false_eq_true, ite_false, ite_true, hρ, hc, hnormalFun]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- A singleton physical parent and an independent scalar child retain
both entropy convergence and sampled-surprise homogeneity on the actual
meshes, at arbitrary real admissible depths. -/
theorem scalar_prefix_homogeneity (hm : 0 ≤ m) (kind : Bool) (u : ℝ) (L : Fin 4 → ℝ)
    (hadm : matchedDepthAdmissible m L u) (d : ℝ) :
    ∃ a : ℝ,
      Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
        (A.limits.physicalAt u L)
        (fun l => scalarGridObservation (A.limits.precisionAt l) d
          (if kind then A.limits.normalAt l else A.limits.timeAt l)) a ∧
      Tendsto (fun l => Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt
        (A.limits.meshAt l).p (A.limits.scalarBinAt kind d l) (A.limits.physicalAt u L l) /
          Real.log (1 / A.limits.precisionAt l)) atTop (𝓝 a) := by
  have hpoint : Fin.snoc L u ∈ matchedProfileDomain m := by
    simpa only [matchedProfileDomain, Set.mem_setOf_eq, depthTimeSplit_snoc] using hadm
  let Qp : Fin 1 → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m} :=
    fun _ => ⟨Fin.snoc L u, hpoint⟩
  obtain ⟨a, _ha, H⟩ := A.scalar_homogeneity hm false kind Qp d
  have Hnew : Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (A.limits.physicalAt u L)
      (fun l => scalarGridObservation (A.limits.precisionAt l) d
        (if kind then A.limits.normalAt l else A.limits.timeAt l)) a := by
    refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ (fun _ _ _ => Iff.rfl) H
    intro l ω ω'
    simp only [physicalParentAt, Bool.false_eq_true, ite_false, Prod.mk.injEq,
      true_and, physicalTupleAt_eq_iff_raw, DyadicShapeTimeLimits.physicalAt,
      physicalGridObservation_eq_iff_raw, Fin.forall_fin_one, Qp,
      Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨a, Hnew, ?_⟩
  have hh := homogeneous_obs_condEnt_tendsto _ _ (fun l => (A.limits.meshAt l).nonneg) _ _ Hnew
  apply hh.congr
  intro l
  apply congrArg (fun x : ℝ => x / Real.log (1 / A.limits.precisionAt l))
  have heq := Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt_congr
    (A.limits.meshAt l).p
    (scalarGridObservation (A.limits.precisionAt l) d
      (if kind then A.limits.normalAt l else A.limits.timeAt l))
    (A.limits.scalarBinAt kind d l) (A.limits.physicalAt u L l) (A.limits.physicalAt u L l)
    (fun ω ω' => scalarGridObservation_eq_iff _ _ _ ω ω') (fun _ _ => Iff.rfl)
  convert heq using 1 <;> congr 1

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
