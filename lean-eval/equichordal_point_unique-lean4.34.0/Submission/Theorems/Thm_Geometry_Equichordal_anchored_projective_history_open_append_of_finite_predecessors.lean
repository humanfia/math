import Submission.P2M.Sol_cb7abfc472f344809d9f82add9098c27
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories

open Geometry.Equichordal Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.anchored_projective_history_open_append_of_finite_predecessors {B ι : Type*} [TopologicalSpace B] [T2Space B]
    [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ)
    (s : B → B) (hs : IsOpenEmbedding s)
    (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z)))
    (f : ι → B → CP2) (hf : ∀ i, Continuous (f i))
    (hinj : ∀ z, Function.Injective (fun i => f i z))
    (hfull : ∀ z p, CartesianProjectiveRelation b p (φ (s z)) ↔
      ∃ i, f i z = p) :
    (∀ n, IsOpenEmbedding (anchoredHistoryAppend s h n)) ∧
    (IsCompact (closure (range s)) →
      ∀ n, IsCompact (closure (range (anchoredHistoryAppend s h n)))) := by
  first
    | (revert B ι b φ hφ s hs h f hf hinj hfull; exact @_root_.P2M_Sol_cb7abfc472f344809d9f82add9098c27.solution)
    | (revert B ι b φ hφ s hs h f hf hinj hfull; exact no_implicit_lambda% _root_.P2M_Sol_cb7abfc472f344809d9f82add9098c27.solution)
    | (revert B ι b φ hφ s hs h f hf hinj hfull; exact _root_.P2M_Sol_cb7abfc472f344809d9f82add9098c27.solution)
    | (apply _root_.P2M_Sol_cb7abfc472f344809d9f82add9098c27.solution <;> assumption)
    | exact _root_.P2M_Sol_cb7abfc472f344809d9f82add9098c27.solution
    | (intros; apply _root_.P2M_Sol_cb7abfc472f344809d9f82add9098c27.solution <;> assumption)
