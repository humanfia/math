import Submission.P2M.Sol_3ab4ebd4039a4304bce63eaf98483f0d
import Mathlib.Topology.Covering.Basic

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finite_continuous_graphs_open_lift {ι X Y Z : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    (f : ι → X → Y) (hf : ∀ i, Continuous (f i))
    (hinj : ∀ x, Function.Injective (fun i => f i x))
    (a : Z → X) (ha : IsOpenEmbedding a) (g : Z → Y) (hg : Continuous g)
    (h : ∀ z, ∃ i, f i (a z) = g z) :
    IsOpenEmbedding (fun z =>
      (⟨(a z, g z), h z⟩ : {p : X × Y | ∃ i, f i p.1 = p.2})) := by
  first
    | (revert ι X Y Z f hf hinj a ha g hg h; exact @_root_.P2M_Sol_3ab4ebd4039a4304bce63eaf98483f0d.solution)
    | (revert ι X Y Z f hf hinj a ha g hg h; exact no_implicit_lambda% _root_.P2M_Sol_3ab4ebd4039a4304bce63eaf98483f0d.solution)
    | (revert ι X Y Z f hf hinj a ha g hg h; exact _root_.P2M_Sol_3ab4ebd4039a4304bce63eaf98483f0d.solution)
    | (apply _root_.P2M_Sol_3ab4ebd4039a4304bce63eaf98483f0d.solution <;> assumption)
    | exact _root_.P2M_Sol_3ab4ebd4039a4304bce63eaf98483f0d.solution
    | (intros; apply _root_.P2M_Sol_3ab4ebd4039a4304bce63eaf98483f0d.solution <;> assumption)
