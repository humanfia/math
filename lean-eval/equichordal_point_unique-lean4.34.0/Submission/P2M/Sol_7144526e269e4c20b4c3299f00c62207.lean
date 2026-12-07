import Submission.P2M.Context_b5613e662d7c4cadbbdd8bbeecc43c20
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryModel
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_projective_model_exceptional_values
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjectiveExceptionalLocus_compl
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_connected_components_fiber_bound
                                                                
                                                                       
                                                                                                    
                                                                                  
                                                                                         

open Geometry.Equichordal Filter Metric Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_7144526e269e4c20b4c3299f00c62207.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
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
  classical
  let S : Set A.Carrier := {x | ¬ (A.history x).IsOrdinary}
  let E : Set (ball (0 : ℂ) D.r) := A.parameter '' S
  have hordinary : ∀ x : A.Carrier, (A.history x).IsOrdinary ↔
      ∀ i, anchoredHistoryPhase (A.history x) i ∉
        cartesianProjectiveExceptionalLocus (cfg.b : ℂ) := by
    intro x
    exact forall_congr' (fun i =>
      (cartesianProjectiveExceptionalLocus_compl (cfg.b : ℂ)
        (anchoredHistoryPhase (A.history x) i)).symm)
  have hS : S = ⋃ i : Fin (n + 1),
      {x | anchoredHistoryPhase (A.history x) i ∈
        cartesianProjectiveExceptionalLocus (cfg.b : ℂ)} := by
    ext x
    change ¬ (A.history x).IsOrdinary ↔ _
    rw [hordinary x]
    simp only [not_forall, not_not, mem_iUnion, mem_ofPred_eq]
  have hdata := boundaryAnchoredHistory_projective_model_exceptional_values cfg D n
    A.parameter A.parameter_proper.isClosedMap A.parameter_open
    A.history A.history_parameter A.phase_lifts
  dsimp only at hdata
  rw [← hS] at hdata
  obtain ⟨_, _, hSclosed, hSdiscrete, hEclosed, hEdiscrete, hEopen, hEdense,
    hzero, hcompact, hradius, _⟩ := hdata
  let : PreconnectedSpace (ball (0 : ℂ) D.r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) D.r).isPreconnected
  let : LocallyConnectedSpace A.Carrier := ChartedSpace.locallyConnectedSpace ℂ A.Carrier
  let z₀ : ball (0 : ℂ) D.r := ⟨0, by simpa using D.r_pos⟩
  obtain ⟨hfinite, hcard⟩ :=
    (closed_open_map_connected_components_fiber_bound A.parameter
      A.parameter_proper.isClosedMap A.parameter_open).2.2 z₀ (A.parameter_finite z₀)
  have hgood : ∀ y : ball (0 : ℂ) D.r, y ∉ E ↔
      ∀ x : A.Carrier, A.parameter x = y → (A.history x).IsOrdinary := by
    intro y
    constructor
    · intro hy x hx
      by_contra hn
      exact hy ⟨x, hn, hx⟩
    · rintro hall ⟨x, hx, hxy⟩
      exact hx (hall x hxy)
  refine ⟨hfinite, hcard, hSclosed, hSdiscrete, hEclosed, hEdiscrete,
    hEopen, hEdense, hzero, hcompact, hgood, ?_⟩
  obtain ⟨r, hr, hrD, hgoodr⟩ := hradius
  exact ⟨r, hr, hrD, fun x hx => (hgood (A.parameter x)).mp (hgoodr _ hx) x rfl⟩

