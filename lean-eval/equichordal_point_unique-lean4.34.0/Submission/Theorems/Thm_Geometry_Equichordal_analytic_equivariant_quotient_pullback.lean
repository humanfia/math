import Submission.P2M.Sol_c560640defbd4e14a171ae969e93c56b
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Instances.Quotient

open Topology Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_equivariant_quotient_pullback {X Y A B G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [AddGroup G] [AddAction G X] [AddAction G Y]
    (p : X → A) (hp : IsAddQuotientCoveringMap p G)
    (q : Y → B) (hq : IsAddQuotientCoveringMap q G)
    (hX : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => g +ᵥ x))
    (hY : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : Y => g +ᵥ y))
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hequiv : ∀ (g : G) (x : X), f (g +ᵥ x) = g +ᵥ f x) :
    letI : ChartedSpace ℂ A :=
      hp.isCoveringMap.isLocalHomeomorph.chartedSpace hp.surjective
    letI : ChartedSpace ℂ B :=
      hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
    IsManifold 𝓘(ℂ, ℂ) ω A ∧ IsManifold 𝓘(ℂ, ℂ) ω B ∧
    ∃! F : A → B,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F ∧
      (∀ x, F (p x) = q (f x)) ∧
      (IsLocalHomeomorph F ↔ IsLocalHomeomorph f) ∧
      ∃ e : X ≃ₜ {v : A × Y // F v.1 = q v.2},
        ∀ x, (e x).val = (p x, f x) := by
  first
    | (revert X Y A B G p hp q hq hX hY f hf hequiv; exact @_root_.P2M_Sol_c560640defbd4e14a171ae969e93c56b.solution)
    | (revert X Y A B G p hp q hq hX hY f hf hequiv; exact no_implicit_lambda% _root_.P2M_Sol_c560640defbd4e14a171ae969e93c56b.solution)
    | (revert X Y A B G p hp q hq hX hY f hf hequiv; exact _root_.P2M_Sol_c560640defbd4e14a171ae969e93c56b.solution)
    | (apply _root_.P2M_Sol_c560640defbd4e14a171ae969e93c56b.solution <;> assumption)
    | exact _root_.P2M_Sol_c560640defbd4e14a171ae969e93c56b.solution
    | (intros; apply _root_.P2M_Sol_c560640defbd4e14a171ae969e93c56b.solution <;> assumption)
