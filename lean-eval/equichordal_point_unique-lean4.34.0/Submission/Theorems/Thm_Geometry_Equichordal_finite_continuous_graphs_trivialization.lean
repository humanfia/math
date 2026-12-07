import Submission.P2M.Sol_32b88672f1134f00b6e820d4338f6206
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousOn

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finite_continuous_graphs_trivialization {ι X Y : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : ι → X → Y) (hf : ∀ i, Continuous (f i))
    (hinj : ∀ x, Function.Injective (fun i ↦ f i x)) :
    ∃ e : (ι × X) ≃ₜ {p : X × Y | ∃ i, f i p.1 = p.2},
      ∀ i x, (e (i, x)).val = (x, f i x) := by
  first
    | (revert ι X Y f hf hinj; exact @_root_.P2M_Sol_32b88672f1134f00b6e820d4338f6206.solution)
    | (revert ι X Y f hf hinj; exact no_implicit_lambda% _root_.P2M_Sol_32b88672f1134f00b6e820d4338f6206.solution)
    | (revert ι X Y f hf hinj; exact _root_.P2M_Sol_32b88672f1134f00b6e820d4338f6206.solution)
    | (apply _root_.P2M_Sol_32b88672f1134f00b6e820d4338f6206.solution <;> assumption)
    | exact _root_.P2M_Sol_32b88672f1134f00b6e820d4338f6206.solution
    | (intros; apply _root_.P2M_Sol_32b88672f1134f00b6e820d4338f6206.solution <;> assumption)
