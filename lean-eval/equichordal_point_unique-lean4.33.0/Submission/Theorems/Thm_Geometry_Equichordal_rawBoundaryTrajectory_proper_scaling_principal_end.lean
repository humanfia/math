import Submission.P2M.Sol_b15fa473012b46d4b8c7f7b6d90c1059
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Connected.LocallyConnected

open Geometry.Equichordal Set Metric Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_scaling_principal_end (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    (p : M → DirectLimit (BoundaryAnchoredHistory D) T.transition) (hp : Continuous p)
    (q : M → {z : ℂ // z ≠ 0}) (hq : IsProperMap q) (hqopen : IsOpenMap q)
    (hqfinite : ∀ z, (q ⁻¹' {z}).Finite)
    (hpq : ∀ m, T.parameter (p m) = (q m).val)
    (S : M ≃ₜ M) (hshift : ∀ m, p (S m) = T.shift (p m)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < D.r ∧
      ∀ m, ‖(q m).val‖ < ε →
        p m ∈ range (fun H : BoundaryAnchoredHistory D 0 =>
          (⟦⟨0, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
        T.phase (p m) = affineToCP2 (D.B.Φs (q m).val) := by
  first
    | (revert cfg D T M p hp q hq hqopen hqfinite hpq S hshift; exact @_root_.P2M_Sol_b15fa473012b46d4b8c7f7b6d90c1059.solution)
    | (revert cfg D T M p hp q hq hqopen hqfinite hpq S hshift; exact no_implicit_lambda% _root_.P2M_Sol_b15fa473012b46d4b8c7f7b6d90c1059.solution)
    | (revert cfg D T M p hp q hq hqopen hqfinite hpq S hshift; exact _root_.P2M_Sol_b15fa473012b46d4b8c7f7b6d90c1059.solution)
    | (apply _root_.P2M_Sol_b15fa473012b46d4b8c7f7b6d90c1059.solution <;> assumption)
    | exact _root_.P2M_Sol_b15fa473012b46d4b8c7f7b6d90c1059.solution
    | (intros; apply _root_.P2M_Sol_b15fa473012b46d4b8c7f7b6d90c1059.solution <;> assumption)
