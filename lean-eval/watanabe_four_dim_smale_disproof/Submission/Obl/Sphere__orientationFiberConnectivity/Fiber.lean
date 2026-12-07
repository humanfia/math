import Submission.Lib.PrincipalDelooping
import Submission.Obl.Frames__sixthHomotopyViaSpinCover.Homotopy

namespace Submission.Obl.Sphere__orientationFiberConnectivity
open scoped Topology
open Submission.Lib.PathFiber
open Submission.Lib.PrincipalDelooping (pathConnected_fiber subsingleton_pi_fiber piFiberEquiv)
open Submission.Obl.Frames__sixthHomotopyViaSpinCover (piMap)

noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem simplyConnected_of_pi_one (x : X) [PathConnectedSpace X] [Subsingleton (π_ 1 X x)] :
    SimplyConnectedSpace X := by
  have h := (HomotopyGroup.pi1EquivFundamentalGroup (x := x)).symm.injective.subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun y p ↦ ?_⟩
  have := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := X) y x).injective.subsingleton
  exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath
    (Subsingleton.elim (FundamentalGroup.fromPath (.mk p)) 1))

/-- The fiber conclusions of the orientation-map statement, at any map with the
specified behavior on homotopy groups. -/
theorem orientation_fiber_of_piMap (f : C(X, Y)) (x : X) [PathConnectedSpace X]
    [SimplyConnectedSpace Y] [Subsingleton (π_ 1 X x)] [Subsingleton (π_ 2 X x)]
    (hB : ∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (π_ i Y (f x)))
    (hf : Function.Bijective (piMap (N := Fin 3) f (x := x) rfl)) :
    SimplyConnectedSpace (Space f (f x)) ∧
    (∀ i : ℕ, 2 ≤ i → i < 4 → Subsingleton (π_ i (Space f (f x)) (basepoint f x))) ∧
    Nonempty (π_ 6 (Space f (f x)) (basepoint f x) ≃ π_ 6 X x) := by
  have := pathConnected_fiber f x
  have := hB 2 (by decide) (by decide)
  have := hB 4 (by decide) (by decide)
  have := hB 6 (by decide) (by decide)
  have := hB 7 (by decide) (by decide)
  have := subsingleton_pi_fiber f x 1 (fun _ _ _ ↦ Subsingleton.elim ..)
    (fun _ ↦ ⟨1, Subsingleton.elim ..⟩)
  refine ⟨simplyConnected_of_pi_one (basepoint f x), ?_, ⟨(piFiberEquiv f x 6).toEquiv⟩⟩
  intro i hi hj
  interval_cases i
  · exact subsingleton_pi_fiber f x 2 (fun _ _ _ ↦ Subsingleton.elim ..) hf.2
  · exact subsingleton_pi_fiber f x 3 hf.1 (fun _ ↦ ⟨1, Subsingleton.elim ..⟩)

end
end Submission.Obl.Sphere__orientationFiberConnectivity
