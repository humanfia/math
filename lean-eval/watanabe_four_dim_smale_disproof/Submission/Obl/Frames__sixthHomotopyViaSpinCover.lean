import Mathlib
import Submission.Lib.FramedDisk
import Submission.Obl.Frames__sixthHomotopyViaSpinCover.Orthogonalization

/-! The sixth homotopy group of the frame space, via the quaternion covering. -/
namespace Submission.Obl.Frames__sixthHomotopyViaSpinCover

private noncomputable def sphereCoords :
    UnitQuat ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype fun x ↦ by
    change x ∈ Metric.sphere 0 1 ↔ Quaternion.linearIsometryEquivTuple x ∈ Metric.sphere 0 1
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]

end Submission.Obl.Frames__sixthHomotopyViaSpinCover

open Submission.Obl.Frames__sixthHomotopyViaSpinCover in
theorem Submission.Frames.sixthHomotopyViaSpinCover : ∃ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Nonempty ((HomotopyGroup.Pi 6 (Submission.Lib.FramedDisk.Frame 4) (Submission.Lib.FramedDisk.standard 4)) ≃* ((HomotopyGroup.Pi 6 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b) × (HomotopyGroup.Pi 6 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b))) := by
  let q : UnitQuat := 1
  let p : C(UnitQuat × UnitQuat, Ortho) := ⟨spin, spin_continuous⟩
  let cover := piCover (N := Fin 6) p spin_isCoveringMap (x := (q, q)) spin.map_one
  let coords := piHomeomorph (N := Fin 6) sphereCoords (x := q) rfl
  exact ⟨sphereCoords q, ⟨frameOrthoEquiv.trans (cover.symm.trans
    ((piProduct q q).trans (coords.prodCongr coords)))⟩⟩
