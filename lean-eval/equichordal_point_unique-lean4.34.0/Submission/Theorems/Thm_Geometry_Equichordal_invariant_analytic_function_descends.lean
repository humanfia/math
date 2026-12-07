import Submission.P2M.Sol_f9d0beee878f48f0933830d0b5e93eac
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set ChartedSpace IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.invariant_analytic_function_descends {M Q G : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [AddGroup G] [AddAction G M]
    (f : M → Q) (hf : IsAddQuotientCoveringMap f G)
    (hact : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : M => g +ᵥ x))
    (F : M → ℂ) (hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F)
    (hFinv : ∀ (g : G) (x : M), F (g +ᵥ x) = F x) :
    letI : ChartedSpace ℂ Q :=
      hf.isCoveringMap.isLocalHomeomorph.chartedSpace hf.surjective
    ∃! H : Q → ℂ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H ∧
      ∀ x, H (f x) = F x := by
  first
    | (revert M Q G f hf hact F hF hFinv; exact @_root_.P2M_Sol_f9d0beee878f48f0933830d0b5e93eac.solution)
    | (revert M Q G f hf hact F hF hFinv; exact no_implicit_lambda% _root_.P2M_Sol_f9d0beee878f48f0933830d0b5e93eac.solution)
    | (revert M Q G f hf hact F hF hFinv; exact _root_.P2M_Sol_f9d0beee878f48f0933830d0b5e93eac.solution)
    | (apply _root_.P2M_Sol_f9d0beee878f48f0933830d0b5e93eac.solution <;> assumption)
    | exact _root_.P2M_Sol_f9d0beee878f48f0933830d0b5e93eac.solution
    | (intros; apply _root_.P2M_Sol_f9d0beee878f48f0933830d0b5e93eac.solution <;> assumption)
