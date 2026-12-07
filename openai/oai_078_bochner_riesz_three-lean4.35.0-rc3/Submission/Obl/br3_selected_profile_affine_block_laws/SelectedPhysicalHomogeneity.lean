/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedPhysicalHomogeneity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedPhysicalHomogeneity.lean. All previous attributions retained below.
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
set_option maxHeartbeats 1600000 in
/-- Every real finite physical parent/child tuple on the actual selected
mesh has the exponent fixed by the INITIAL mixed profile. All grids use
the mesh's original bounded normal; no new partition is selected. -/
theorem physical_homogeneity (hm : 0 ≤ m) {kp kc : ℕ} (flag : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (Qc : Fin kc → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) :
    ∃ a : ℝ,
      Tendsto (realTestCenters A.depths A.depths_dense (mixedPhysicalProfile A.selection.profile) flag Qp Qc) atTop (𝓝 a) ∧
      Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
        (fun l => physicalParentAt (A.limits.precisionAt l) m flag (fun j => (Qp j).val)
          (A.limits.timeAt l) (A.limits.normalAt l) (A.limits.particleAt l)
          (A.limits.VAt l) (A.limits.AAt l))
        (fun l => physicalTupleAt (A.limits.precisionAt l) m (fun j => (Qc j).val)
          (A.limits.timeAt l) (A.limits.normalAt l) (A.limits.particleAt l)
          (A.limits.VAt l) (A.limits.AAt l)) a := by
  obtain ⟨a, ha, hall⟩ := exists_mesh_real_mixed_physical_profiles A.initial (criticalNormal A.initial)
    A.depths A.depths_dense A.scalarDepths A.scalar_zero A.selection hm flag Qp Qc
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
    simp only [physicalTupleAt_eq_iff_raw, hρ, hV, hA, hc]
    rw [hnormalFun l]

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
