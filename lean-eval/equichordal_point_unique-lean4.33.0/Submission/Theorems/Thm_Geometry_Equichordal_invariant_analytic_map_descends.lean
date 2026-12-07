import Submission.P2M.Sol_77033d6ed9674f78b46be04575272462
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Instances.Quotient

open Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.invariant_analytic_map_descends {M Q N G : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [AddGroup G] [AddAction G M]
    (f : M → Q) (hf : IsAddQuotientCoveringMap f G)
    (hact : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : M => g +ᵥ x))
    (F : M → N) (hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F)
    (hFinv : ∀ (g : G) (x : M), F (g +ᵥ x) = F x) :
    letI : ChartedSpace ℂ Q :=
      hf.isCoveringMap.isLocalHomeomorph.chartedSpace hf.surjective
    ∃! H : Q → N, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H ∧
      ∀ x, H (f x) = F x := by
  first
    | (revert M Q N G f hf hact F hF hFinv; exact @_root_.P2M_Sol_77033d6ed9674f78b46be04575272462.solution)
    | (revert M Q N G f hf hact F hF hFinv; exact no_implicit_lambda% _root_.P2M_Sol_77033d6ed9674f78b46be04575272462.solution)
    | (revert M Q N G f hf hact F hF hFinv; exact _root_.P2M_Sol_77033d6ed9674f78b46be04575272462.solution)
    | (apply _root_.P2M_Sol_77033d6ed9674f78b46be04575272462.solution <;> assumption)
    | exact _root_.P2M_Sol_77033d6ed9674f78b46be04575272462.solution
    | (intros; apply _root_.P2M_Sol_77033d6ed9674f78b46be04575272462.solution <;> assumption)
