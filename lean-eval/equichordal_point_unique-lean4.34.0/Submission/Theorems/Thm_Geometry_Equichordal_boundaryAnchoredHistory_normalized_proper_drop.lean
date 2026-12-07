import Submission.P2M.Sol_ea687a1d43974975b294cfa08d2b771a
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_normalized_proper_drop (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    {X Y M E : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (i : BoundaryAnchoredHistory D n → M) (hi : IsClosedEmbedding i)
    (p : X → BoundaryAnchoredHistory D n)
    (q : Y → BoundaryAnchoredHistory D (n + 1))
    (hpc : Continuous p) (hqc : Continuous q)
    (hpproper : IsProperMap (fun x => anchoredHistoryParameter (p x)))
    (hqproper : IsProperMap (fun y => anchoredHistoryParameter (q y)))
    (hpfinite : ∀ z, {x | anchoredHistoryParameter (p x) = z}.Finite)
    (hqfinite : ∀ z, {y | anchoredHistoryParameter (q y) = z}.Finite)
    (hplocal : ∀ x, ∃ U ∈ 𝓝 x, InjOn p U)
    (hpsep : Injective (pointedImageGerm p))
    (hpa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p))
    (hqa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
      (fun y => i (anchoredHistoryDrop n (q y))))
    (hpimage : range p = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary})
    (hqimage : range q = closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary}) :
    ∃ δ : Y → X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω δ ∧ IsOpenMap δ ∧ IsProperMap δ ∧
      (∀ x, (δ ⁻¹' {x}).Finite) ∧ Surjective δ ∧
      (∀ y, p (δ y) = anchoredHistoryDrop n (q y)) ∧
      (∀ y, anchoredHistoryParameter (p (δ y)) = anchoredHistoryParameter (q y)) ∧
      (∀ y (j : Fin (n + 1)),
        anchoredHistoryPhase (p (δ y)) j = anchoredHistoryPhase (q y) j.succ) ∧
      (∀ y, pointedImageGerm p (δ y) =
        pointedImageGerm (fun z => (anchoredHistoryDrop n (q z) : BoundaryAnchoredHistory D n)) y) ∧
      ∀ k : Y → X, Continuous k →
        (∀ y, p (k y) = anchoredHistoryDrop n (q y)) → k = δ := by
  first
    | (revert cfg D n X Y M E i hi p q hpc hqc hpproper hqproper hpfinite hqfinite hplocal hpsep hpa hqa hpimage hqimage; exact @_root_.P2M_Sol_ea687a1d43974975b294cfa08d2b771a.solution)
    | (revert cfg D n X Y M E i hi p q hpc hqc hpproper hqproper hpfinite hqfinite hplocal hpsep hpa hqa hpimage hqimage; exact no_implicit_lambda% _root_.P2M_Sol_ea687a1d43974975b294cfa08d2b771a.solution)
    | (revert cfg D n X Y M E i hi p q hpc hqc hpproper hqproper hpfinite hqfinite hplocal hpsep hpa hqa hpimage hqimage; exact _root_.P2M_Sol_ea687a1d43974975b294cfa08d2b771a.solution)
    | (apply _root_.P2M_Sol_ea687a1d43974975b294cfa08d2b771a.solution <;> assumption)
    | exact _root_.P2M_Sol_ea687a1d43974975b294cfa08d2b771a.solution
    | (intros; apply _root_.P2M_Sol_ea687a1d43974975b294cfa08d2b771a.solution <;> assumption)
