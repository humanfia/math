import Submission.P2M.Sol_6f7aa79ba9854fc89e647d7412fe6db3
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set ChartedSpace IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_manifold_quotient_of_analytic_action {M Q G : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [AddGroup G] [AddAction G M]
    (f : M → Q) (hf : IsAddQuotientCoveringMap f G)
    (hact : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : M => g +ᵥ x)) :
    letI : ChartedSpace ℂ Q :=
      hf.isCoveringMap.isLocalHomeomorph.chartedSpace hf.surjective
    IsManifold 𝓘(ℂ, ℂ) ω Q ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧
      ∀ e : OpenPartialHomeomorph Q M, (e.symm : M → Q) = f →
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source := by
  first
    | (revert M Q G f hf hact; exact @_root_.P2M_Sol_6f7aa79ba9854fc89e647d7412fe6db3.solution)
    | (revert M Q G f hf hact; exact no_implicit_lambda% _root_.P2M_Sol_6f7aa79ba9854fc89e647d7412fe6db3.solution)
    | (revert M Q G f hf hact; exact _root_.P2M_Sol_6f7aa79ba9854fc89e647d7412fe6db3.solution)
    | (apply _root_.P2M_Sol_6f7aa79ba9854fc89e647d7412fe6db3.solution <;> assumption)
    | exact _root_.P2M_Sol_6f7aa79ba9854fc89e647d7412fe6db3.solution
    | (intros; apply _root_.P2M_Sol_6f7aa79ba9854fc89e647d7412fe6db3.solution <;> assumption)
