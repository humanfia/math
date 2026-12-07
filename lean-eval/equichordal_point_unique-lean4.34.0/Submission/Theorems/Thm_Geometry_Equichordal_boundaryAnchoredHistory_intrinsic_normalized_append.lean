import Submission.P2M.Sol_07d12e0f602c4c518301150f934511e2
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryTubes
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_intrinsic_normalized_append (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
      (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)))
    {X Y : Type}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    (p : X → BoundaryAnchoredHistory D n)
    (q : Y → BoundaryAnchoredHistory D (n + 1))
    (hp : IsProperMap p) (hq : IsProperMap q)
    (hplocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn p W)
    (hqlocal : ∀ y, ∃ W ∈ 𝓝 y, InjOn q W)
    (hpsep : Injective (pointedImageGerm p))
    (hqsep : Injective (pointedImageGerm q))
    (hpimage : range p = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary})
    (hqimage : range q = closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary})
    (hpparam : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => (anchoredHistoryParameter (p x)).val))
    (hqparam : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun y => (anchoredHistoryParameter (q y)).val))
    (hpphase : ∀ j : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
      (fun x => anchoredHistoryPhase (p x) j))
    (hqphase : ∀ j : Fin (n + 2), HasLocalHolomorphicProjectiveLifts 2
      (fun y => anchoredHistoryPhase (q y) j)) :
    ∃ ht : IsOpenEmbedding (anchoredHistoryAppend (boundaryHistoryScale D) h n),
      let t := anchoredHistoryAppend (boundaryHistoryScale D) h n
      let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
      ∃ e : X ≃ₜ V,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm ∧
        IsOpenEmbedding (fun x => (e x).val) ∧
        IsCompact (closure (range (fun x => (e x).val))) ∧
        (∀ x, q (e x).val = t (p x)) ∧
        range (fun x => (e x).val) = q ⁻¹' range t ∧
        (∀ x, pointedImageGerm q (e x).val = pointedImageGerm (t ∘ p) x) ∧
        (∀ k : X → Y, Continuous k → (∀ x, q (k x) = t (p x)) →
          k = fun x => (e x).val) ∧
        (∀ a : BoundaryAnchoredHistory D n,
          ∃ d : {x : X // p x = a} ≃ₜ {y : Y // q y = t a},
            ∀ x, (d x).val = (e x.val).val) ∧
        (∃ d : X ≃ₜ {z : BoundaryAnchoredHistory D n × Y // t z.1 = q z.2},
          ∀ x, (d x).val = (p x, (e x).val)) ∧
        (∀ x, (anchoredHistoryParameter (q (e x).val)).val =
          (D.B.μ : ℂ) * (anchoredHistoryParameter (p x)).val) ∧
        (∀ x (j : Fin (n + 1)), anchoredHistoryPhase (q (e x).val) j.castSucc =
          anchoredHistoryPhase (p x) j) ∧
        (∀ x, anchoredHistoryPhase (q (e x).val) (Fin.last (n + 1)) =
          boundaryHistoryAnchor D (boundaryHistoryScale D (anchoredHistoryParameter (p x)))) ∧
        ∀ x, boundaryHistoryCoordinate D (n + 1) (q (e x).val) =
          boundaryHistoryCoordinate D n (p x) := by
  first
    | (revert cfg D n h X Y p q hp hq hplocal hqlocal hpsep hqsep hpimage hqimage hpparam hqparam hpphase hqphase; exact @_root_.P2M_Sol_07d12e0f602c4c518301150f934511e2.solution)
    | (revert cfg D n h X Y p q hp hq hplocal hqlocal hpsep hqsep hpimage hqimage hpparam hqparam hpphase hqphase; exact no_implicit_lambda% _root_.P2M_Sol_07d12e0f602c4c518301150f934511e2.solution)
    | (revert cfg D n h X Y p q hp hq hplocal hqlocal hpsep hqsep hpimage hqimage hpparam hqparam hpphase hqphase; exact _root_.P2M_Sol_07d12e0f602c4c518301150f934511e2.solution)
    | (apply _root_.P2M_Sol_07d12e0f602c4c518301150f934511e2.solution <;> assumption)
    | exact _root_.P2M_Sol_07d12e0f602c4c518301150f934511e2.solution
    | (intros; apply _root_.P2M_Sol_07d12e0f602c4c518301150f934511e2.solution <;> assumption)
