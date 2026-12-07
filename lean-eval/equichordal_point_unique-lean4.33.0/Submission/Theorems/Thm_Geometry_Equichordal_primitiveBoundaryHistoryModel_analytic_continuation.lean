import Submission.P2M.Sol_222cbbc0a93d40d99bfa8a203fd304df
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal Set Topology Filter Metric Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.primitiveBoundaryHistoryModel_analytic_continuation (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (N : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n)
    (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
      (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z))) :
    ∃ step : ∀ n, (N n).carrier → (N (n + 1)).carrier,
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (step n) ∧
        IsOpenEmbedding (step n) ∧ IsCompact (closure (range (step n))) ∧
        (∀ x, (N (n + 1)).history (step n x) =
          anchoredHistoryAppend (boundaryHistoryScale D) h n ((N n).history x)) ∧
        range (step n) = (N (n + 1)).history ⁻¹'
          range (anchoredHistoryAppend (boundaryHistoryScale D) h n)) ∧
      ∃ f : ∀ i j, i ≤ j → C((N i).carrier, (N j).carrier),
        ∃ ds : DirectedSystem (fun n => (N n).carrier) (f · · ·),
          (∀ i j hij x, f i j hij x = Nat.leRecOn hij (fun {n} => step n) x) ∧
          (letI := ds;
            let X := DirectLimit (fun n => (N n).carrier) f
            T2Space X ∧ SecondCountableTopology X ∧ LocallyCompactSpace X ∧
            (∀ n, IsOpenEmbedding (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) ∧
              IsCompact (closure (range (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X))))) ∧
            (∀ K : Set X, IsCompact K → ∃ n, ∃ L : Set (N n).carrier,
              IsCompact L ∧ (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) '' L = K) ∧
            ∃ c : ChartedSpace ℂ X, letI := c;
              IsManifold 𝓘(ℂ, ℂ) ω X ∧
              (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X))) ∧
              ∃ (Ψ : X → ℂ) (Sh : X → CP2),
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ψ ∧
                HasLocalHolomorphicProjectiveLifts 2 Sh ∧
                (∀ n (x : (N n).carrier),
                  Ψ ⟦⟨n, x⟩⟧ = ((D.B.μ : ℂ) ^ n)⁻¹ *
                    (anchoredHistoryParameter ((N n).history x)).val ∧
                  Sh ⟦⟨n, x⟩⟧ = anchoredHistoryPhase ((N n).history x) 0) ∧
                Surjective Ψ ∧ IsOpenMap Ψ ∧
                (∀ z : ℂ, IsDiscrete (Ψ ⁻¹' {z})) ∧
                (∀ x, ¬ ∀ᶠ y in 𝓝 x, Ψ y = Ψ x) ∧
                ∀ x, ¬ ∀ᶠ y in 𝓝 x, Sh y = Sh x) := by
  first
    | (revert cfg D N h; exact @_root_.P2M_Sol_222cbbc0a93d40d99bfa8a203fd304df.solution)
    | (revert cfg D N h; exact no_implicit_lambda% _root_.P2M_Sol_222cbbc0a93d40d99bfa8a203fd304df.solution)
    | (revert cfg D N h; exact _root_.P2M_Sol_222cbbc0a93d40d99bfa8a203fd304df.solution)
    | (apply _root_.P2M_Sol_222cbbc0a93d40d99bfa8a203fd304df.solution <;> assumption)
    | exact _root_.P2M_Sol_222cbbc0a93d40d99bfa8a203fd304df.solution
    | (intros; apply _root_.P2M_Sol_222cbbc0a93d40d99bfa8a203fd304df.solution <;> assumption)
