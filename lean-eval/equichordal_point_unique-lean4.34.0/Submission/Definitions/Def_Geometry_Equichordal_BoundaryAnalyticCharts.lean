import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal
open Topology Filter Metric Set

structure RegularBoundaryGermAt (C : Set Plane) (p : Plane) where
  parametrization : ℝ → Plane
  analytic : AnalyticAt ℝ parametrization 0
  center : parametrization 0 = p
  map_nhds : Filter.map parametrization (nhds 0) = nhdsWithin p C
  yCoord_eq : ∀ᶠ t : ℝ in nhds 0, (parametrization t) 1 = t

structure BoundaryAnalyticChart (C : Set Plane) where
  source : Set ℝ
  source_open : IsOpen source
  target : Set C
  target_open : IsOpen target
  center : C
  center_mem_target : center ∈ target
  parametrization : ℝ → Plane
  parametrization_mem : ∀ t, parametrization t ∈ C
  coordinate : Plane → ℝ
  parametrization_analytic :
    AnalyticOnNhd ℝ parametrization source
  coordinate_analytic : ∀ q : C, q ∈ target →
    AnalyticAt ℝ coordinate q.1
  parametrization_target : ∀ t, t ∈ source →
    (⟨parametrization t, parametrization_mem t⟩ : C) ∈ target
  coordinate_source : ∀ q : C, q ∈ target →
    coordinate q.1 ∈ source
  coordinate_parametrization : ∀ t, t ∈ source →
    coordinate (parametrization t) = t
  parametrization_coordinate : ∀ q : C, q ∈ target →
    parametrization (coordinate q.1) = q.1

end Geometry.Equichordal
