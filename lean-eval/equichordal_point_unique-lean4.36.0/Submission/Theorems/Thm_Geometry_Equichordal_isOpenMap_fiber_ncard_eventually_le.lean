import Submission.P2M.Sol_bffccd470e2d43adb4c8e62b828a78f6
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Card

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isOpenMap_fiber_ncard_eventually_le {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    (f : E → X) (hopen : IsOpenMap f) (hfinite : ∀ y : X, (f ⁻¹' {y}).Finite) :
    ∀ y : X, ∀ᶠ z in 𝓝 y, (f ⁻¹' {y}).ncard ≤ (f ⁻¹' {z}).ncard := by
  first
    | (revert E X f hopen hfinite; exact @_root_.P2M_Sol_bffccd470e2d43adb4c8e62b828a78f6.solution)
    | (revert E X f hopen hfinite; exact no_implicit_lambda% _root_.P2M_Sol_bffccd470e2d43adb4c8e62b828a78f6.solution)
    | (revert E X f hopen hfinite; exact _root_.P2M_Sol_bffccd470e2d43adb4c8e62b828a78f6.solution)
    | (apply _root_.P2M_Sol_bffccd470e2d43adb4c8e62b828a78f6.solution <;> assumption)
    | exact _root_.P2M_Sol_bffccd470e2d43adb4c8e62b828a78f6.solution
    | (intros; apply _root_.P2M_Sol_bffccd470e2d43adb4c8e62b828a78f6.solution <;> assumption)
