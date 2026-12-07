import Submission.P2M.Sol_2a04d7c5ef3841ae8b1621ef1534dd39
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Set.Card

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isCoveringMapOn_fiber_ncard_locally_constant {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (f : E → X) (s : Set X) (hf : IsCoveringMapOn f s) :
    IsLocallyConstant (fun x : s => (f ⁻¹' {x.1}).ncard) := by
  first
    | (revert E X f s hf; exact @_root_.P2M_Sol_2a04d7c5ef3841ae8b1621ef1534dd39.solution)
    | (revert E X f s hf; exact no_implicit_lambda% _root_.P2M_Sol_2a04d7c5ef3841ae8b1621ef1534dd39.solution)
    | (revert E X f s hf; exact _root_.P2M_Sol_2a04d7c5ef3841ae8b1621ef1534dd39.solution)
    | (apply _root_.P2M_Sol_2a04d7c5ef3841ae8b1621ef1534dd39.solution <;> assumption)
    | exact _root_.P2M_Sol_2a04d7c5ef3841ae8b1621ef1534dd39.solution
    | (intros; apply _root_.P2M_Sol_2a04d7c5ef3841ae8b1621ef1534dd39.solution <;> assumption)
