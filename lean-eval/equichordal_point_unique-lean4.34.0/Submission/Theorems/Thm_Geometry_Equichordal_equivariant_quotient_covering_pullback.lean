import Submission.P2M.Sol_c3763b0ec9f34094aa50c61bbbee2e61
import Mathlib.Topology.Covering.Quotient

open Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.equivariant_quotient_covering_pullback {X Y A B G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B]
    [AddGroup G] [AddAction G X] [AddAction G Y]
    (p : X → A) (hp : IsAddQuotientCoveringMap p G)
    (q : Y → B) (hq : IsAddQuotientCoveringMap q G)
    (f : X → Y) (hf : Continuous f)
    (hequiv : ∀ (g : G) (x : X), f (g +ᵥ x) = g +ᵥ f x) :
    ∃ F : A → B, Continuous F ∧ (∀ x, F (p x) = q (f x)) ∧
      (∀ F' : A → B, (∀ x, F' (p x) = q (f x)) → F' = F) ∧
      ∃ e : X ≃ₜ {v : A × Y // F v.1 = q v.2},
        ∀ x, (e x).1 = (p x, f x) := by
  first
    | (revert X Y A B G p hp q hq f hf hequiv; exact @_root_.P2M_Sol_c3763b0ec9f34094aa50c61bbbee2e61.solution)
    | (revert X Y A B G p hp q hq f hf hequiv; exact no_implicit_lambda% _root_.P2M_Sol_c3763b0ec9f34094aa50c61bbbee2e61.solution)
    | (revert X Y A B G p hp q hq f hf hequiv; exact _root_.P2M_Sol_c3763b0ec9f34094aa50c61bbbee2e61.solution)
    | (apply _root_.P2M_Sol_c3763b0ec9f34094aa50c61bbbee2e61.solution <;> assumption)
    | exact _root_.P2M_Sol_c3763b0ec9f34094aa50c61bbbee2e61.solution
    | (intros; apply _root_.P2M_Sol_c3763b0ec9f34094aa50c61bbbee2e61.solution <;> assumption)
