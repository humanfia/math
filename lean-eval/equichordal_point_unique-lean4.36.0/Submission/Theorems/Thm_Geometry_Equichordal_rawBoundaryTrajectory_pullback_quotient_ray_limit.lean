import Submission.P2M.Sol_ae8a63f53d0d43eeb446b6ee2633eaa1
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.GroupWithZero

open Geometry.Equichordal Filter Topology Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_pullback_quotient_ray_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X Q E : Type*} [TopologicalSpace X] [T3Space X] [Nonempty X]
    [TopologicalSpace Q] [T2Space Q] [TopologicalSpace E] [T2Space E]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hfiber : ∀ v : Fin 2 → ℂ, IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (hs0 : ∀ x, T.parameter (P x 0) ≠ 0)
    (q : X → Q) (hq : Continuous q)
    (τ : Q → E) (hτ : Continuous τ)
    (ρ : ℂˣ → E) (hρ : IsLocalHomeomorph ρ)
    (e : X ≃ₜ {v : Q × ℂˣ // τ v.1 = ρ v.2})
    (he : ∀ x, (e x).val = (q x, Units.mk0 (T.parameter (P x 0)) (hs0 x)))
    (g : Q → ℂ) (hg : Continuous g)
    (hprod : ∀ x, g (q x) = T.parameter (P x 0) * T.parameter (P x 1))
    (F : ℝ → Q) (hF : ∀ᶠ t in atTop, ContinuousAt F t)
    (z : ℂˣ) (c : ℂ)
    (hτlim : Tendsto (τ ∘ F) atTop (𝓝 (ρ z)))
    (hglim : Tendsto (g ∘ F) atTop (𝓝 c)) :
    ∃! y : Q, τ y = ρ z ∧ g y = c ∧ Tendsto F atTop (𝓝 y) := by
  first
    | (revert cfg D T X Q E P hP hfiber hs0 q hq τ hτ ρ hρ e he g hg hprod F hF z c hτlim hglim; exact @_root_.P2M_Sol_ae8a63f53d0d43eeb446b6ee2633eaa1.solution)
    | (revert cfg D T X Q E P hP hfiber hs0 q hq τ hτ ρ hρ e he g hg hprod F hF z c hτlim hglim; exact no_implicit_lambda% _root_.P2M_Sol_ae8a63f53d0d43eeb446b6ee2633eaa1.solution)
    | (revert cfg D T X Q E P hP hfiber hs0 q hq τ hτ ρ hρ e he g hg hprod F hF z c hτlim hglim; exact _root_.P2M_Sol_ae8a63f53d0d43eeb446b6ee2633eaa1.solution)
    | (apply _root_.P2M_Sol_ae8a63f53d0d43eeb446b6ee2633eaa1.solution <;> assumption)
    | exact _root_.P2M_Sol_ae8a63f53d0d43eeb446b6ee2633eaa1.solution
    | (intros; apply _root_.P2M_Sol_ae8a63f53d0d43eeb446b6ee2633eaa1.solution <;> assumption)
