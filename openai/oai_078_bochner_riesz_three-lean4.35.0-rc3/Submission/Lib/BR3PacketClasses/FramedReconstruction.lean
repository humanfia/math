/-
Adapted from: here:o016
Reconstruct actual physical velocity-cell references from native framed floor coordinates.
Written in this workspace using Mathlib norm identities and the scalar grid reference.
-/

import Submission.Lib.BR3PacketClasses.FramedGrid
import Submission.Lib.BR3PacketClasses.GridReconstruction

namespace Submission.Lib.BR3PacketClasses

/-- Reconstruct a physical lower corner from the ACTUAL framed coarse
velocity grid, including an arbitrary shift of its lattice. -/
noncomputable def framedGridReference (U : GridPlane →ₗᵢ[ℝ] GridPlane)
    (ref : GridPlane) (width : ℝ) (shift : Fin 2 → ℝ) (cell : Fin 2 → ℤ) : GridPlane :=
  ref+(U.toLinearIsometryEquiv rfl).symm
    (WithLp.toLp 2 (fun j => gridReference width (shift j) (cell j)))

/-- A scalar coordinate box has a fixed Euclidean radius. -/
theorem plane_norm_le_two_mul {v : GridPlane} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ j, |v j| ≤ s) : ‖v‖ ≤ 2*s := by
  have h0 := (sq_le_sq₀ (abs_nonneg (v 0)) hs).mpr (h 0)
  have h1 := (sq_le_sq₀ (abs_nonneg (v 1)) hs).mpr (h 1)
  rw [sq_abs] at h0 h1
  have hn := EuclideanSpace.real_norm_sq_eq v
  simp only [Fin.sum_univ_two] at hn
  nlinarith [norm_nonneg v]

/-- Native coarse floor coordinates DERIVE the physical patch bound.
The fine frame and fine lattice origin may be entirely independent. -/
theorem framedGridReference_error (U : GridPlane →ₗᵢ[ℝ] GridPlane)
    (ref v : GridPlane) {width : ℝ} (hw : 0 < width) (shift : Fin 2 → ℝ)
    (cell : Fin 2 → ℤ)
    (hcell : ∀ j, cell j=⌊(U (v-ref)) j/width-shift j⌋) :
    ‖v-framedGridReference U ref width shift cell‖ ≤ 2*width := by
  let z : GridPlane := WithLp.toLp 2 (fun j => gridReference width (shift j) (cell j))
  have heq : U (v-framedGridReference U ref width shift cell)=U (v-ref)-z := by
    have hid : v-framedGridReference U ref width shift cell=
        (v-ref)-(U.toLinearIsometryEquiv rfl).symm z := by
      dsimp only [framedGridReference,z]
      abel
    rw [hid,map_sub]
    exact congrArg (fun x => U (v-ref)-x) ((U.toLinearIsometryEquiv rfl).apply_symm_apply z)
  rw [← U.norm_map,heq]
  apply plane_norm_le_two_mul hw.le
  intro j
  have h := gridReference_error (x:=(U (v-ref)) j) (shift:=shift j) hw
  rw [← hcell j] at h
  simpa only [PiLp.sub_apply,PiLp.toLp_apply,z] using h

end Submission.Lib.BR3PacketClasses
