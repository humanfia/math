import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic

namespace Geometry.Equichordal

open Set Filter Topology Metric
open scoped Manifold ContDiff

/-- A finite analytic model over the original fan disk carrying actual anchored
projective histories. The history evaluation need not be injective or cover every
raw history. Homogeneous representatives may have isolated common zeros. -/
structure BoundaryHistoryModel (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) where
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [hausdorff : T2Space Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [charts : ChartedSpace ℂ Carrier]
  [manifold : IsManifold 𝓘(ℂ, ℂ) ω Carrier]
  parameter : Carrier → ball (0 : ℂ) D.r
  parameter_proper : IsProperMap parameter
  parameter_surjective : Function.Surjective parameter
  parameter_open : IsOpenMap parameter
  parameter_finite : ∀ z, (parameter ⁻¹' {z}).Finite
  parameter_analytic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (parameter x).val)
  history : Carrier → BoundaryAnchoredHistory D n
  history_continuous : Continuous history
  history_parameter : ∀ x, anchoredHistoryParameter (history x) = parameter x
  homogeneous : Fin (n + 1) → Carrier → Fin 3 → ℂ
  homogeneous_analytic : ∀ i,
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (homogeneous i)
  height_no_zero_germ : ∀ i x, ¬ ∀ᶠ y in 𝓝 x, homogeneous i y 2 = 0
  projectivizes : ∀ i x (h : homogeneous i x ≠ 0),
    anchoredHistoryPhase (history x) i = projectivizeVector 2 (homogeneous i x) h
  phase_lifts : ∀ i,
    HasLocalHolomorphicProjectiveLifts 2 (fun x => anchoredHistoryPhase (history x) i)

attribute [instance] BoundaryHistoryModel.topology BoundaryHistoryModel.hausdorff
  BoundaryHistoryModel.secondCountable BoundaryHistoryModel.charts BoundaryHistoryModel.manifold

end Geometry.Equichordal
