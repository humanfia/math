import Submission.P2M.Sol_acd66c94866a41958c476532a0aaf6f1
import Mathlib.Topology.Covering.Quotient
import Mathlib.Tactic

open Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.quotient_local_section_eq_action_germ {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddGroup G] [AddAction G X] (f : X → Y)
    (hf : IsAddQuotientCoveringMap f G)
    (e : OpenPartialHomeomorph Y X) (he : (e.symm : X → Y) = f)
    (x : X) (hx : f x ∈ e.source) :
    ∃ g : G, e (f x) = g +ᵥ x ∧
      (fun z => e (f z)) =ᶠ[𝓝 x] (fun z => g +ᵥ z) := by
  first
    | (revert X Y G f hf e he x hx; exact @_root_.P2M_Sol_acd66c94866a41958c476532a0aaf6f1.solution)
    | (revert X Y G f hf e he x hx; exact no_implicit_lambda% _root_.P2M_Sol_acd66c94866a41958c476532a0aaf6f1.solution)
    | (revert X Y G f hf e he x hx; exact _root_.P2M_Sol_acd66c94866a41958c476532a0aaf6f1.solution)
    | (apply _root_.P2M_Sol_acd66c94866a41958c476532a0aaf6f1.solution <;> assumption)
    | exact _root_.P2M_Sol_acd66c94866a41958c476532a0aaf6f1.solution
    | (intros; apply _root_.P2M_Sol_acd66c94866a41958c476532a0aaf6f1.solution <;> assumption)
