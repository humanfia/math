import Submission.P2M.Sol_9e62430b603145d085dcfe7de6a6704e
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories

open Geometry.Equichordal Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.anchored_projective_history_open_precompact_append {B : Type*} [TopologicalSpace B] [T2Space B]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ)
    (s : B → B) (hs : IsOpenEmbedding s)
    (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z)))
    (hzero : IsOpen (range (anchoredHistoryAppend s h 0))) :
    (∀ n, IsOpenEmbedding (anchoredHistoryAppend s h n)) ∧
    (IsCompact (closure (range s)) →
      ∀ n, IsCompact (closure (range (anchoredHistoryAppend s h n)))) := by
  first
    | (revert B b φ hφ s hs h hzero; exact @_root_.P2M_Sol_9e62430b603145d085dcfe7de6a6704e.solution)
    | (revert B b φ hφ s hs h hzero; exact no_implicit_lambda% _root_.P2M_Sol_9e62430b603145d085dcfe7de6a6704e.solution)
    | (revert B b φ hφ s hs h hzero; exact _root_.P2M_Sol_9e62430b603145d085dcfe7de6a6704e.solution)
    | (apply _root_.P2M_Sol_9e62430b603145d085dcfe7de6a6704e.solution <;> assumption)
    | exact _root_.P2M_Sol_9e62430b603145d085dcfe7de6a6704e.solution
    | (intros; apply _root_.P2M_Sol_9e62430b603145d085dcfe7de6a6704e.solution <;> assumption)
