import Submission.P2M.Sol_c537e4eb55d2458b9fe658ff0935ea00
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isLocalHomeomorphOn_pullback {E X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (f : E → X) (g : Y → X) (hg : Continuous g)
    (s : Set E) (hf : IsLocalHomeomorphOn f s) :
    IsLocalHomeomorphOn
      (fun z : {z : Y × E // g z.1 = f z.2} => z.val.1)
      {z | z.val.2 ∈ s} := by
  first
    | (revert E X Y f g hg s hf; exact @_root_.P2M_Sol_c537e4eb55d2458b9fe658ff0935ea00.solution)
    | (revert E X Y f g hg s hf; exact no_implicit_lambda% _root_.P2M_Sol_c537e4eb55d2458b9fe658ff0935ea00.solution)
    | (revert E X Y f g hg s hf; exact _root_.P2M_Sol_c537e4eb55d2458b9fe658ff0935ea00.solution)
    | (apply _root_.P2M_Sol_c537e4eb55d2458b9fe658ff0935ea00.solution <;> assumption)
    | exact _root_.P2M_Sol_c537e4eb55d2458b9fe658ff0935ea00.solution
    | (intros; apply _root_.P2M_Sol_c537e4eb55d2458b9fe658ff0935ea00.solution <;> assumption)
