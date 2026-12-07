import Submission.P2M.Sol_7144526e269e4c20b4c3299f00c62207
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryModel
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Card

open Geometry.Equichordal Filter Metric Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryHistoryModel_ordinary_parameter_locus (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (A : BoundaryHistoryModel cfg D n) :
    let S : Set A.Carrier := {x | ¬ (A.history x).IsOrdinary}
    let E : Set (ball (0 : ℂ) D.r) := A.parameter '' S
    Finite (ConnectedComponents A.Carrier) ∧
    Nat.card (ConnectedComponents A.Carrier) ≤
      (A.parameter ⁻¹' {⟨0, by simpa using D.r_pos⟩}).ncard ∧
    IsClosed S ∧ IsDiscrete S ∧ IsClosed E ∧ IsDiscrete E ∧ IsOpen Eᶜ ∧ Dense Eᶜ ∧
    (⟨0, by simpa using D.r_pos⟩ : ball (0 : ℂ) D.r) ∉ E ∧
    (∀ K : Set (ball (0 : ℂ) D.r), IsCompact K → (K ∩ E).Finite) ∧
    (∀ y : ball (0 : ℂ) D.r, y ∉ E ↔
      ∀ x : A.Carrier, A.parameter x = y → (A.history x).IsOrdinary) ∧
    (∃ r : ℝ, 0 < r ∧ r ≤ D.r ∧ ∀ x : A.Carrier,
      ‖(A.parameter x).val‖ < r → (A.history x).IsOrdinary) := by
  first
    | (revert cfg D n A; exact @_root_.P2M_Sol_7144526e269e4c20b4c3299f00c62207.solution)
    | (revert cfg D n A; exact no_implicit_lambda% _root_.P2M_Sol_7144526e269e4c20b4c3299f00c62207.solution)
    | (revert cfg D n A; exact _root_.P2M_Sol_7144526e269e4c20b4c3299f00c62207.solution)
    | (apply _root_.P2M_Sol_7144526e269e4c20b4c3299f00c62207.solution <;> assumption)
    | exact _root_.P2M_Sol_7144526e269e4c20b4c3299f00c62207.solution
    | (intros; apply _root_.P2M_Sol_7144526e269e4c20b4c3299f00c62207.solution <;> assumption)
