import Submission.P2M.Sol_ba523d64f59b4389895fdfa4ba2d03e7
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.anchored_projective_history_parameter_localHomeomorph {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ)
    (s : Set (CartesianProjectiveArrow b))
    (hs : IsLocalHomeomorphOn (fun a : CartesianProjectiveArrow b => a.val.2) s)
    (n : ℕ) :
    IsLocalHomeomorphOn (anchoredHistoryParameter (b := b) (φ := φ) (n := n))
      {x | ∀ i : Fin n,
        (⟨(anchoredHistoryPhase x i.castSucc, anchoredHistoryPhase x i.succ),
          x.val.2.property i⟩ : CartesianProjectiveArrow b) ∈ s} := by
  first
    | (revert B b φ hφ s hs n; exact @_root_.P2M_Sol_ba523d64f59b4389895fdfa4ba2d03e7.solution)
    | (revert B b φ hφ s hs n; exact no_implicit_lambda% _root_.P2M_Sol_ba523d64f59b4389895fdfa4ba2d03e7.solution)
    | (revert B b φ hφ s hs n; exact _root_.P2M_Sol_ba523d64f59b4389895fdfa4ba2d03e7.solution)
    | (apply _root_.P2M_Sol_ba523d64f59b4389895fdfa4ba2d03e7.solution <;> assumption)
    | exact _root_.P2M_Sol_ba523d64f59b4389895fdfa4ba2d03e7.solution
    | (intros; apply _root_.P2M_Sol_ba523d64f59b4389895fdfa4ba2d03e7.solution <;> assumption)
