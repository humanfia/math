import Submission.P2M.Sol_5cb7e5d068334b0e8f3c551db6c2d57d
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.continuous_germ_lift_of_compact_injective {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    (f : X → Z) (g : Y → Z) (a : X) (b : Y) (K : Set Y)
    (hK : IsCompact K) (hKb : K ∈ 𝓝 b)
    (hg : ContinuousOn g K) (hginj : InjOn g K)
    (hf : ∀ᶠ x in 𝓝 a, ContinuousAt f x) (hcenter : f a = g b)
    (himage : Filter.map f (𝓝 a) ≤ Filter.map g (𝓝 b)) :
    ∃ h : X → Y, h a = b ∧ (∀ᶠ x in 𝓝 a, ContinuousAt h x) ∧
      (g ∘ h =ᶠ[𝓝 a] f) ∧
      ∀ k : X → Y, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] h := by
  first
    | (revert X Y Z f g a b K hK hKb hg hginj hf hcenter himage; exact @_root_.P2M_Sol_5cb7e5d068334b0e8f3c551db6c2d57d.solution)
    | (revert X Y Z f g a b K hK hKb hg hginj hf hcenter himage; exact no_implicit_lambda% _root_.P2M_Sol_5cb7e5d068334b0e8f3c551db6c2d57d.solution)
    | (revert X Y Z f g a b K hK hKb hg hginj hf hcenter himage; exact _root_.P2M_Sol_5cb7e5d068334b0e8f3c551db6c2d57d.solution)
    | (apply _root_.P2M_Sol_5cb7e5d068334b0e8f3c551db6c2d57d.solution <;> assumption)
    | exact _root_.P2M_Sol_5cb7e5d068334b0e8f3c551db6c2d57d.solution
    | (intros; apply _root_.P2M_Sol_5cb7e5d068334b0e8f3c551db6c2d57d.solution <;> assumption)
