import Submission.P2M.Sol_c30e8645b09a4a98aaa95c21b0d71905
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.anchored_projective_history_initialPhase_locally_injective {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (hφ : Function.Injective φ)
    (s : Set (CartesianProjectiveArrow b))
    (hs : IsLocalHomeomorphOn (fun a : CartesianProjectiveArrow b => a.val.1) s)
    (n : ℕ) (x : AnchoredProjectiveHistory b φ n)
    (hx : ∀ i : Fin n,
      (⟨(anchoredHistoryPhase x i.castSucc, anchoredHistoryPhase x i.succ),
        x.val.2.property i⟩ : CartesianProjectiveArrow b) ∈ s) :
    ∃ U : Set (AnchoredProjectiveHistory b φ n), IsOpen U ∧ x ∈ U ∧
      InjOn (fun y : AnchoredProjectiveHistory b φ n => anchoredHistoryPhase y 0) U := by
  first
    | (revert B b φ hφ s hs n x hx; exact @_root_.P2M_Sol_c30e8645b09a4a98aaa95c21b0d71905.solution)
    | (revert B b φ hφ s hs n x hx; exact no_implicit_lambda% _root_.P2M_Sol_c30e8645b09a4a98aaa95c21b0d71905.solution)
    | (revert B b φ hφ s hs n x hx; exact _root_.P2M_Sol_c30e8645b09a4a98aaa95c21b0d71905.solution)
    | (apply _root_.P2M_Sol_c30e8645b09a4a98aaa95c21b0d71905.solution <;> assumption)
    | exact _root_.P2M_Sol_c30e8645b09a4a98aaa95c21b0d71905.solution
    | (intros; apply _root_.P2M_Sol_c30e8645b09a4a98aaa95c21b0d71905.solution <;> assumption)
