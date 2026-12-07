import Submission.P2M.Sol_f01418573b644bafa8b0e9737e4931f1
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Normed.Group.Bounded

open Geometry.Equichordal Set Topology TopologicalSpace Filter Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_scalar_family_bounded_stage (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    (p : M → DirectLimit (BoundaryAnchoredHistory D) T.transition) (hp : Continuous p)
    (q : M → {z : ℂ // z ≠ 0}) (hq : IsProperMap q) (hqopen : IsOpenMap q)
    (hqfinite : ∀ z, (q ⁻¹' {z}).Finite)
    (hpq : ∀ m, T.parameter (p m) = (q m).val)
    (U : Opens {z : ℂ // z ≠ 0}) (hUconn : IsPreconnected (U : Set {z : ℂ // z ≠ 0}))
    (hUne : (U : Set {z : ℂ // z ≠ 0}).Nonempty)
    (hUbound : Bornology.IsBounded (Subtype.val '' (U : Set {z : ℂ // z ≠ 0}))) :
    Finite (ConnectedComponents (q ⁻¹' (U : Set {z : ℂ // z ≠ 0}))) ∧
      ∃ n : ℕ,
        p '' (q ⁻¹' (U : Set {z : ℂ // z ≠ 0})) ⊆
          range (fun H : BoundaryAnchoredHistory D n =>
            (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
        IsCompact (closure (p '' (q ⁻¹' (U : Set {z : ℂ // z ≠ 0})))) := by
  first
    | (revert cfg D T M p hp q hq hqopen hqfinite hpq U hUconn hUne hUbound; exact @_root_.P2M_Sol_f01418573b644bafa8b0e9737e4931f1.solution)
    | (revert cfg D T M p hp q hq hqopen hqfinite hpq U hUconn hUne hUbound; exact no_implicit_lambda% _root_.P2M_Sol_f01418573b644bafa8b0e9737e4931f1.solution)
    | (revert cfg D T M p hp q hq hqopen hqfinite hpq U hUconn hUne hUbound; exact _root_.P2M_Sol_f01418573b644bafa8b0e9737e4931f1.solution)
    | (apply _root_.P2M_Sol_f01418573b644bafa8b0e9737e4931f1.solution <;> assumption)
    | exact _root_.P2M_Sol_f01418573b644bafa8b0e9737e4931f1.solution
    | (intros; apply _root_.P2M_Sol_f01418573b644bafa8b0e9737e4931f1.solution <;> assumption)
