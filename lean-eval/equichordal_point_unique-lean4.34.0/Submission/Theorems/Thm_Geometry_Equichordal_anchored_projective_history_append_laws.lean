import Submission.P2M.Sol_3c4e6bb59cbe4272bec3ad940ac806f6
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.anchored_projective_history_append_laws {B : Type*} (b : ℂ) (φ : B → CP2)
    (s : B → B) (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z))) :
    (∀ n (x : AnchoredProjectiveHistory b φ n),
      anchoredHistoryParameter (anchoredHistoryAppend s h n x) =
        s (anchoredHistoryParameter x) ∧
      ∀ i, anchoredHistoryPhase (anchoredHistoryAppend s h n x) i.castSucc =
        anchoredHistoryPhase x i) ∧
    (∀ z, anchoredHistoryDrop 0 (anchoredHistoryAppend s h 0 (anchoredHistoryZero φ z)) =
      anchoredHistoryZero φ (s z)) ∧
    (∀ n (x : AnchoredProjectiveHistory b φ (n + 1)),
      anchoredHistoryDrop (n + 1) (anchoredHistoryAppend s h (n + 1) x) =
        anchoredHistoryAppend s h n (anchoredHistoryDrop n x)) ∧
    (∀ n (x : AnchoredProjectiveHistory b φ n)
      (y : AnchoredProjectiveHistory b φ (n + 2)),
      anchoredHistoryDrop (n + 1) y = anchoredHistoryAppend s h n x →
      ∃ z : AnchoredProjectiveHistory b φ (n + 1),
        anchoredHistoryDrop n z = x ∧ anchoredHistoryAppend s h (n + 1) z = y) ∧
    (∀ n, range (anchoredHistoryAppend s h n) =
      anchoredHistoryLastEdge n ⁻¹' range (anchoredHistoryAppend s h 0)) := by
  first
    | (revert B b φ s h; exact @_root_.P2M_Sol_3c4e6bb59cbe4272bec3ad940ac806f6.solution)
    | (revert B b φ s h; exact no_implicit_lambda% _root_.P2M_Sol_3c4e6bb59cbe4272bec3ad940ac806f6.solution)
    | (revert B b φ s h; exact _root_.P2M_Sol_3c4e6bb59cbe4272bec3ad940ac806f6.solution)
    | (apply _root_.P2M_Sol_3c4e6bb59cbe4272bec3ad940ac806f6.solution <;> assumption)
    | exact _root_.P2M_Sol_3c4e6bb59cbe4272bec3ad940ac806f6.solution
    | (intros; apply _root_.P2M_Sol_3c4e6bb59cbe4272bec3ad940ac806f6.solution <;> assumption)
