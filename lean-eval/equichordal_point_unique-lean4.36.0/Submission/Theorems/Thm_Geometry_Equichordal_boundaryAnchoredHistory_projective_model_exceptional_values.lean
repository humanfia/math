import Submission.P2M.Sol_95a1d6268cd74458b625f73d56bff4f6
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveDivisors
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Card

open Geometry.Equichordal Filter Metric Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_projective_model_exceptional_values {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (q : M → ball (0 : ℂ) D.r) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (H : M → BoundaryAnchoredHistory D n)
    (hparam : ∀ x, anchoredHistoryParameter (H x) = q x)
    (hlifts : ∀ i : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
      (fun x => anchoredHistoryPhase (H x) i)) :
    let Z : Fin (n + 1) → Set M := fun i =>
      {x | anchoredHistoryPhase (H x) i ∈ cartesianProjectiveExceptionalLocus (cfg.b : ℂ)}
    let S : Set M := ⋃ i, Z i
    let E : Set (ball (0 : ℂ) D.r) := q '' S
    (InjOn H (q ⁻¹' {⟨0, by simpa using D.r_pos⟩}) →
      Finite (ConnectedComponents M) ∧ Nat.card (ConnectedComponents M) ≤ 2 ^ n) ∧
    (∀ i x, ¬ ∀ᶠ t in 𝓝 x, t ∈ Z i) ∧
    IsClosed S ∧ IsDiscrete S ∧ IsClosed E ∧ IsDiscrete E ∧ IsOpen Eᶜ ∧ Dense Eᶜ ∧
    (⟨0, by simpa using D.r_pos⟩ : ball (0 : ℂ) D.r) ∉ E ∧
    (∀ K : Set (ball (0 : ℂ) D.r), IsCompact K → (K ∩ E).Finite) ∧
    (∃ r : ℝ, 0 < r ∧ r ≤ D.r ∧ ∀ y : ball (0 : ℂ) D.r, ‖y.val‖ < r → y ∉ E) ∧
    (∀ y ∉ E, ∀ x, q x = y → ∀ i (v : Fin 3 → ℂ) (hv : v ≠ 0),
      projectivizeVector 2 v hv = anchoredHistoryPhase (H x) i →
      v 2 ≠ 0 ∧ (v 0 - (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2 ≠ 0 ∧
        (v 0 + (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2 ≠ 0) := by
  first
    | (revert M cfg D n q hclosed hopen H hparam hlifts; exact @_root_.P2M_Sol_95a1d6268cd74458b625f73d56bff4f6.solution)
    | (revert M cfg D n q hclosed hopen H hparam hlifts; exact no_implicit_lambda% _root_.P2M_Sol_95a1d6268cd74458b625f73d56bff4f6.solution)
    | (revert M cfg D n q hclosed hopen H hparam hlifts; exact _root_.P2M_Sol_95a1d6268cd74458b625f73d56bff4f6.solution)
    | (apply _root_.P2M_Sol_95a1d6268cd74458b625f73d56bff4f6.solution <;> assumption)
    | exact _root_.P2M_Sol_95a1d6268cd74458b625f73d56bff4f6.solution
    | (intros; apply _root_.P2M_Sol_95a1d6268cd74458b625f73d56bff4f6.solution <;> assumption)
