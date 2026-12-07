import Submission.P2M.Sol_da412d3947384cad98b2f218abd934ca
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

open Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.continuous_finite_branch_selection {I X Y : Type*} [Finite I]
    [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (g : I → X → Y)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hsep : ∀ i j, g i = g j ∨ ∀ x, g i x ≠ g j x)
    (hmem : ∀ x, ∃ i, f x = g i x) :
    ∃ i, f = g i := by
  first
    | (revert I X Y f g hf hg hsep hmem; exact @_root_.P2M_Sol_da412d3947384cad98b2f218abd934ca.solution)
    | (revert I X Y f g hf hg hsep hmem; exact no_implicit_lambda% _root_.P2M_Sol_da412d3947384cad98b2f218abd934ca.solution)
    | (revert I X Y f g hf hg hsep hmem; exact _root_.P2M_Sol_da412d3947384cad98b2f218abd934ca.solution)
    | (apply _root_.P2M_Sol_da412d3947384cad98b2f218abd934ca.solution <;> assumption)
    | exact _root_.P2M_Sol_da412d3947384cad98b2f218abd934ca.solution
    | (intros; apply _root_.P2M_Sol_da412d3947384cad98b2f218abd934ca.solution <;> assumption)
