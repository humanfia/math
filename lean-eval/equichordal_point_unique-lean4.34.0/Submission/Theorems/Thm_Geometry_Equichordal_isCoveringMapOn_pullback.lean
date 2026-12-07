import Submission.P2M.Sol_20f0622226da41748e6b8344a18e9810
import Mathlib.Topology.Covering.Basic

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isCoveringMapOn_pullback {E X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (f : E → X) (g : Y → X) (hg : Continuous g)
    (s : Set X) (hf : IsCoveringMapOn f s) :
    IsCoveringMapOn (fun z : {z : Y × E // g z.1 = f z.2} => z.val.1)
      (g ⁻¹' s) := by
  first
    | (revert E X Y f g hg s hf; exact @_root_.P2M_Sol_20f0622226da41748e6b8344a18e9810.solution)
    | (revert E X Y f g hg s hf; exact no_implicit_lambda% _root_.P2M_Sol_20f0622226da41748e6b8344a18e9810.solution)
    | (revert E X Y f g hg s hf; exact _root_.P2M_Sol_20f0622226da41748e6b8344a18e9810.solution)
    | (apply _root_.P2M_Sol_20f0622226da41748e6b8344a18e9810.solution <;> assumption)
    | exact _root_.P2M_Sol_20f0622226da41748e6b8344a18e9810.solution
    | (intros; apply _root_.P2M_Sol_20f0622226da41748e6b8344a18e9810.solution <;> assumption)
