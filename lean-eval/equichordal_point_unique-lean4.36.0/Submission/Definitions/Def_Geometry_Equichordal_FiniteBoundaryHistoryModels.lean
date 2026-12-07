import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic

namespace Geometry.Equichordal

open Set Metric
open scoped Manifold ContDiff

/-- Every phase of a finite history is affine and avoids both centered isotropic divisors. -/
def BoundaryAnchoredHistory.IsOrdinary {cfg : GeneralizedConfig} {D : BoundaryFanData cfg}
    {n : ℕ} (H : BoundaryAnchoredHistory D n) : Prop :=
  ∀ i : Fin (n + 1), ∃ p : ℂ × ℂ,
    anchoredHistoryPhase H i = affineToCP2 p ∧
    (p.1 - (cfg.b : ℂ)) ^ 2 + p.2 ^ 2 ≠ 0 ∧
    (p.1 + (cfg.b : ℂ)) ^ 2 + p.2 ^ 2 ≠ 0

/-- A finite proper analytic curve model of the horizontal anchored histories.
The whole projective history and global homogeneous representatives are retained. -/
structure FiniteBoundaryHistoryModel (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charts : ChartedSpace ℂ carrier]
  [analytic : IsManifold 𝓘(ℂ, ℂ) ω carrier]
  history : carrier → BoundaryAnchoredHistory D n
  history_continuous : Continuous history
  parameter_proper : IsProperMap (fun x => anchoredHistoryParameter (history x))
  parameter_surjective : Function.Surjective (fun x => anchoredHistoryParameter (history x))
  parameter_open : IsOpenMap (fun x => anchoredHistoryParameter (history x))
  parameter_finite : ∀ z, {x | anchoredHistoryParameter (history x) = z}.Finite
  parameter_analytic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
    (fun x => (anchoredHistoryParameter (history x)).val)
  vector : Fin (n + 1) → carrier → Fin 3 → ℂ
  vector_analytic : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (vector i)
  vector_represents : ∀ i x (h : vector i x ≠ 0),
    anchoredHistoryPhase (history x) i = projectivizeVector 2 (vector i x) h
  height_ordinary : ∀ x, (history x).IsOrdinary → ∀ i, vector i x 2 ≠ 0
  covers_ordinary : ∀ H : BoundaryAnchoredHistory D n, H.IsOrdinary → ∃ x, history x = H

attribute [instance] FiniteBoundaryHistoryModel.topology FiniteBoundaryHistoryModel.hausdorff
  FiniteBoundaryHistoryModel.secondCountable FiniteBoundaryHistoryModel.charts
  FiniteBoundaryHistoryModel.analytic

end Geometry.Equichordal
