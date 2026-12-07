import Submission.P2M.Sol_779c7c86b2334435ac8279d34f63ac8c
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.anchored_projective_history_phase_no_constant_germ {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (b : ℂ) (φ : B → CP2) (hφ : Function.Injective φ)
    (s : Set (CartesianProjectiveArrow b))
    (hs : IsLocalHomeomorphOn (fun a : CartesianProjectiveArrow b => a.val.1) s)
    (n : ℕ) (H : X → AnchoredProjectiveHistory b φ n) (hH : Continuous H)
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryParameter (H y) = anchoredHistoryParameter (H x))
    (hdense : Dense {x : X | ∀ i : Fin n,
      (⟨(anchoredHistoryPhase (H x) i.castSucc, anchoredHistoryPhase (H x) i.succ),
        (H x).val.2.property i⟩ : CartesianProjectiveArrow b) ∈ s}) :
    ∀ i : Fin (n + 1), ∀ x : X, ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryPhase (H y) i = anchoredHistoryPhase (H x) i := by
  first
    | (revert B X b φ hφ s hs n H hH hnon hdense; exact @_root_.P2M_Sol_779c7c86b2334435ac8279d34f63ac8c.solution)
    | (revert B X b φ hφ s hs n H hH hnon hdense; exact no_implicit_lambda% _root_.P2M_Sol_779c7c86b2334435ac8279d34f63ac8c.solution)
    | (revert B X b φ hφ s hs n H hH hnon hdense; exact _root_.P2M_Sol_779c7c86b2334435ac8279d34f63ac8c.solution)
    | (apply _root_.P2M_Sol_779c7c86b2334435ac8279d34f63ac8c.solution <;> assumption)
    | exact _root_.P2M_Sol_779c7c86b2334435ac8279d34f63ac8c.solution
    | (intros; apply _root_.P2M_Sol_779c7c86b2334435ac8279d34f63ac8c.solution <;> assumption)
