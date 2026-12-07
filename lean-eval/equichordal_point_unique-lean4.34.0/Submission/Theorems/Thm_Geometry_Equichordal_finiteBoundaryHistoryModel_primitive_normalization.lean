import Submission.P2M.Sol_e76c54bd179e4dda90d004947152cca6
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Maps.OpenQuotient

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finiteBoundaryHistoryModel_primitive_normalization (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (M : FiniteBoundaryHistoryModel cfg D n) :
    ∃ N : PrimitiveBoundaryHistoryModel cfg D n, ∃ ν : M.carrier → N.carrier,
      IsOpenQuotientMap ν ∧ IsProperMap ν ∧
      (∀ z : N.carrier, (ν ⁻¹' {z}).Finite) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ν ∧
      N.history ∘ ν = M.history ∧
      ∀ x, pointedImageGerm N.history (ν x) = pointedImageGerm M.history x := by
  first
    | (revert cfg D n M; exact @_root_.P2M_Sol_e76c54bd179e4dda90d004947152cca6.solution)
    | (revert cfg D n M; exact no_implicit_lambda% _root_.P2M_Sol_e76c54bd179e4dda90d004947152cca6.solution)
    | (revert cfg D n M; exact _root_.P2M_Sol_e76c54bd179e4dda90d004947152cca6.solution)
    | (apply _root_.P2M_Sol_e76c54bd179e4dda90d004947152cca6.solution <;> assumption)
    | exact _root_.P2M_Sol_e76c54bd179e4dda90d004947152cca6.solution
    | (intros; apply _root_.P2M_Sol_e76c54bd179e4dda90d004947152cca6.solution <;> assumption)
