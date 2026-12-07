import Submission.P2M.Sol_d6e29671ca054d8993d82511c8a2b899
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set Topology Filter Metric Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_horizontal_analytic_continuation (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ N : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n,
    ∃ step : ∀ n, (N n).carrier → (N (n + 1)).carrier,
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (step n) ∧
        IsOpenEmbedding (step n) ∧ IsCompact (closure (range (step n))) ∧
        (∀ x, (N (n + 1)).history (step n x) =
          anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow n ((N n).history x)) ∧
        range (step n) = (N (n + 1)).history ⁻¹'
          range (anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow n)) ∧
      ∃ f : ∀ i j, i ≤ j → C((N i).carrier, (N j).carrier),
        ∃ ds : DirectedSystem (fun n => (N n).carrier) (f · · ·),
          (∀ i j hij x, f i j hij x = Nat.leRecOn hij (fun {n} => step n) x) ∧
          (letI := ds;
            let X := DirectLimit (fun n => (N n).carrier) f
            ∃ c : ChartedSpace ℂ X, letI := c;
              IsManifold 𝓘(ℂ, ℂ) ω X ∧ T2Space X ∧ SecondCountableTopology X ∧
              (∀ n, IsOpenEmbedding (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) ∧
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                  (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) ∧
                IsCompact (closure (range (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X))))) ∧
              ∃ P : X → DirectLimit (BoundaryAnchoredHistory D) T.transition,
                IsProperMap P ∧ (∀ y, (P ⁻¹' {y}).Finite) ∧
                (∀ n (x : (N n).carrier), P ⟦⟨n, x⟩⟧ = ⟦⟨n, (N n).history x⟩⟧) ∧
                range P = ⋃ n, (fun H : BoundaryAnchoredHistory D n =>
                  (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ''
                    closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
                (∀ n (S : Set (BoundaryAnchoredHistory D n)),
                  P ⁻¹' ((fun H : BoundaryAnchoredHistory D n =>
                    (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) '' S) =
                    (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) '' ((N n).history ⁻¹' S)) ∧
                (∀ n (H : BoundaryAnchoredHistory D n),
                  (P ⁻¹' {(⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)}).ncard =
                    ((N n).history ⁻¹' {H}).ncard) ∧
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
                Surjective (T.parameter ∘ P) ∧
                HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
                (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
                (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
                  ∃ n, ∃ L : Set (N n).carrier, IsCompact L ∧
                    (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) '' L = P ⁻¹' K) ∧
                (∀ Q : X → DirectLimit (BoundaryAnchoredHistory D) T.transition,
                  (∀ n (x : (N n).carrier), Q ⟦⟨n, x⟩⟧ = ⟦⟨n, (N n).history x⟩⟧) → Q = P) ∧
                ∃ σ : X → X, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
                  IsProperMap σ ∧ (∀ x, (σ ⁻¹' {x}).Finite) ∧ Surjective σ ∧
                  P ∘ σ = T.shift ∘ P ∧
                  (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
                  ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
                    (T.phase (P x)) (T.phase (P (σ x)))) := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_d6e29671ca054d8993d82511c8a2b899.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_d6e29671ca054d8993d82511c8a2b899.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_d6e29671ca054d8993d82511c8a2b899.solution)
    | (apply _root_.P2M_Sol_d6e29671ca054d8993d82511c8a2b899.solution <;> assumption)
    | exact _root_.P2M_Sol_d6e29671ca054d8993d82511c8a2b899.solution
    | (intros; apply _root_.P2M_Sol_d6e29671ca054d8993d82511c8a2b899.solution <;> assumption)
