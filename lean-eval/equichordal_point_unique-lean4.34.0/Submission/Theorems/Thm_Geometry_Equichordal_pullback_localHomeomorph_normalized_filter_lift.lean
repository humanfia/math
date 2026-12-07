import Submission.P2M.Sol_8145d856c0f14588b46f1e5da5c50e4a
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.Basic

open Filter Topology Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.pullback_localHomeomorph_normalized_filter_lift {X Q Z Y A : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace Z]
    [TopologicalSpace Y] [TopologicalSpace A] [Nonempty X]
    (q : X → Q) (s : X → Z) (τ : Q → Y) (ρ : Z → Y)
    (hτ : Continuous τ) (hρ : IsLocalHomeomorph ρ)
    (e : X ≃ₜ {v : Q × Z // τ v.1 = ρ v.2})
    (he : ∀ x, (e x).val = (q x, s x))
    (F : A → Q) (l : Filter A)
    (hF : ∀ᶠ a in l, ContinuousAt F a)
    (z : Z) (hlimit : Tendsto (τ ∘ F) l (𝓝 (ρ z))) :
    ∃ L : A → X,
      (∀ᶠ a in l, ContinuousAt L a ∧ q (L a) = F a) ∧
      Tendsto (s ∘ L) l (𝓝 z) := by
  first
    | (revert X Q Z Y A q s τ ρ hτ hρ e he F l hF z hlimit; exact @_root_.P2M_Sol_8145d856c0f14588b46f1e5da5c50e4a.solution)
    | (revert X Q Z Y A q s τ ρ hτ hρ e he F l hF z hlimit; exact no_implicit_lambda% _root_.P2M_Sol_8145d856c0f14588b46f1e5da5c50e4a.solution)
    | (revert X Q Z Y A q s τ ρ hτ hρ e he F l hF z hlimit; exact _root_.P2M_Sol_8145d856c0f14588b46f1e5da5c50e4a.solution)
    | (apply _root_.P2M_Sol_8145d856c0f14588b46f1e5da5c50e4a.solution <;> assumption)
    | exact _root_.P2M_Sol_8145d856c0f14588b46f1e5da5c50e4a.solution
    | (intros; apply _root_.P2M_Sol_8145d856c0f14588b46f1e5da5c50e4a.solution <;> assumption)
