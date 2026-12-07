import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms

namespace Geometry.Equichordal

open Set Filter Topology
open scoped Manifold ContDiff

/-- A primitive analytic normalization of the horizontal finite anchored histories. -/
structure PrimitiveBoundaryHistoryModel (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charts : ChartedSpace ℂ carrier]
  [analytic : IsManifold 𝓘(ℂ, ℂ) ω carrier]
  history : carrier → BoundaryAnchoredHistory D n
  history_proper : IsProperMap history
  history_finite : ∀ H, (history ⁻¹' {H}).Finite
  history_image : range history = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary}
  history_local : ∀ x, ∃ W : Set carrier, IsOpen W ∧ x ∈ W ∧ InjOn history W
  history_germs : Function.Injective (pointedImageGerm history)
  history_nonconstant : ∀ x, ¬ ∀ᶠ y in 𝓝 x, history y = history x
  ordinary_dense : Dense {x : carrier | (history x).IsOrdinary}
  parameter_proper : IsProperMap (fun x => anchoredHistoryParameter (history x))
  parameter_surjective : Function.Surjective (fun x => anchoredHistoryParameter (history x))
  parameter_open : IsOpenMap (fun x => anchoredHistoryParameter (history x))
  parameter_finite : ∀ z, {x | anchoredHistoryParameter (history x) = z}.Finite
  parameter_analytic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
    (fun x => (anchoredHistoryParameter (history x)).val)
  phase_lifts : ∀ i : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
    (fun x => anchoredHistoryPhase (history x) i)

attribute [instance] PrimitiveBoundaryHistoryModel.topology PrimitiveBoundaryHistoryModel.hausdorff
  PrimitiveBoundaryHistoryModel.secondCountable PrimitiveBoundaryHistoryModel.charts
  PrimitiveBoundaryHistoryModel.analytic

end Geometry.Equichordal
