import Submission.P2M.Sol_4df694c4b43e4e94995ff31ea6b11190
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Fin.Tuple.Basic

open Topology Set Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finite_product_complex_analytic_model {B Y F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [TopologicalSpace B] [T2Space B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ω B]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace G Y] [IsManifold 𝓘(ℂ, G) ω Y]
    (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      ∃ (A : Type) (_ : TopologicalSpace A) (_ : T2Space A)
        (_ : ChartedSpace E A) (_ : IsManifold 𝓘(ℂ, E) ω A),
        ∃ e : (B × (Fin n → Y)) ≃ₜ A,
          ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
            (f : X → B × (Fin n → Y)),
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (e ∘ f) ↔
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ω (fun x => (f x).1) ∧
                ∀ i : Fin n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, G) ω (fun x => (f x).2 i) := by
  first
    | (revert B Y F G n; exact @_root_.P2M_Sol_4df694c4b43e4e94995ff31ea6b11190.solution)
    | (revert B Y F G n; exact no_implicit_lambda% _root_.P2M_Sol_4df694c4b43e4e94995ff31ea6b11190.solution)
    | (revert B Y F G n; exact _root_.P2M_Sol_4df694c4b43e4e94995ff31ea6b11190.solution)
    | (apply _root_.P2M_Sol_4df694c4b43e4e94995ff31ea6b11190.solution <;> assumption)
    | exact _root_.P2M_Sol_4df694c4b43e4e94995ff31ea6b11190.solution
    | (intros; apply _root_.P2M_Sol_4df694c4b43e4e94995ff31ea6b11190.solution <;> assumption)
