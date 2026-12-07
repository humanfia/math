import Submission.P2M.Sol_f3fb7dfe861d47168ba7f7238367c7ef
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.two_ended_projective_cartesian_germ_obstruction (p q : ℂ → CP2)
    (hp : HasLocalHolomorphicProjectiveLifts 2 p)
    (hq : HasLocalHolomorphicProjectiveLifts 2 q)
    (hglue : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z⁻¹ = q z)
    (μ b : ℝ) (hb : b ∈ Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (haff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z ∈ range affineToCP2)
    (hxne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 0 2 (p z) ≠ (b : ℂ))
    (hyne : ∃ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 1 2 (p z) ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), CartesianProjectiveRelation (b : ℂ)
      (p z) (p ((μ : ℂ) * z))) : False := by
  first
    | (revert p q hp hq hglue μ b hb hμeq haff hxne hyne hrel; exact @_root_.P2M_Sol_f3fb7dfe861d47168ba7f7238367c7ef.solution)
    | (revert p q hp hq hglue μ b hb hμeq haff hxne hyne hrel; exact no_implicit_lambda% _root_.P2M_Sol_f3fb7dfe861d47168ba7f7238367c7ef.solution)
    | (revert p q hp hq hglue μ b hb hμeq haff hxne hyne hrel; exact _root_.P2M_Sol_f3fb7dfe861d47168ba7f7238367c7ef.solution)
    | (apply _root_.P2M_Sol_f3fb7dfe861d47168ba7f7238367c7ef.solution <;> assumption)
    | exact _root_.P2M_Sol_f3fb7dfe861d47168ba7f7238367c7ef.solution
    | (intros; apply _root_.P2M_Sol_f3fb7dfe861d47168ba7f7238367c7ef.solution <;> assumption)
