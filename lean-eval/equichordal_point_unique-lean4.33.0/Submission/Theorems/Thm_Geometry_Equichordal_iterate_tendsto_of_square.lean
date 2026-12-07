import Submission.P2M.Sol_7adde9f3b10140eabd93c5ff764220dc
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Parity

open Topology Filter

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.iterate_tendsto_of_square {X : Type*} [TopologicalSpace X]
    (H T : X → X) (p a : X) (hcontinuous : ContinuousAt H a)
    (hsquare : ∀ x, H (H x) = T x) (hfix : H a = a)
    (hlimit : Tendsto (fun n : ℕ => (T^[n]) p) atTop (nhds a)) :
    Tendsto (fun n : ℕ => (H^[n]) p) atTop (nhds a) := by
  first
    | (revert X H T p a hcontinuous hsquare hfix hlimit; exact @_root_.P2M_Sol_7adde9f3b10140eabd93c5ff764220dc.solution)
    | (revert X H T p a hcontinuous hsquare hfix hlimit; exact no_implicit_lambda% _root_.P2M_Sol_7adde9f3b10140eabd93c5ff764220dc.solution)
    | (revert X H T p a hcontinuous hsquare hfix hlimit; exact _root_.P2M_Sol_7adde9f3b10140eabd93c5ff764220dc.solution)
    | (apply _root_.P2M_Sol_7adde9f3b10140eabd93c5ff764220dc.solution <;> assumption)
    | exact _root_.P2M_Sol_7adde9f3b10140eabd93c5ff764220dc.solution
    | (intros; apply _root_.P2M_Sol_7adde9f3b10140eabd93c5ff764220dc.solution <;> assumption)
