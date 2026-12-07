import Submission.Lib.CubicalLoopPowers.Sphere
import Submission.Obl.Configuration__existsPoweredPairDirection.SpherePower
import Submission.Obl.Frames__sixthHomotopyViaSpinCover.Orthogonalization

/- Adapted from this LOT tree, o020, x0047 at 425b098, FrameTorsion.lean. -/

/-! A positive multiple of a five-dimensional based cube of four-frames is null. -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Obl.Frames__sixthHomotopyViaSpinCover
open Submission.Obl.Configuration__existsPoweredPairDirection
open scoped Quaternion

noncomputable section

/-- Vanishing fifth homology gives a null power on the five-sphere, hence a
finite-order based cubical class. -/
theorem fifthQuaternion_isOfFinOrder (u : HomotopyGroup.Pi 5 UnitQuaternion 1) :
    IsOfFinOrder u := by
  have : PathConnectedSpace UnitQuaternion := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      norm_cast
      rw [Quaternion.finrank_eq_four]
      decide) _ zero_le_one)
  exact Submission.Lib.CubicalLoopPowers.torsion_of_sphere_power 4
    (power_null_of_homology 4 (quaternion_homology_zero 5 (by decide))) u

/-- Every cut frame on a based five-cube represents a class of finite order. -/
theorem fifthFrame_isOfFinOrder (u : HomotopyGroup.Pi 5
    (Submission.Lib.FramedDisk.Frame 4) (Submission.Lib.FramedDisk.standard 4)) :
    IsOfFinOrder u := by
  let q := (1 : UnitQuat)
  let p : C(UnitQuat × UnitQuat, Ortho) := ⟨spin, spin_continuous⟩
  let cover := piCover (N := Fin 5) p spin_isCoveringMap (x := (q, q)) spin.map_one
  let e := frameOrthoEquiv.trans (cover.symm.trans (piProduct q q))
  have h : IsOfFinOrder (e u) :=
    IsOfFinOrder.prod_mk (fifthQuaternion_isOfFinOrder (e u).1)
      (fifthQuaternion_isOfFinOrder (e u).2)
  simpa using e.symm.toMonoidHom.isOfFinOrder h

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod
