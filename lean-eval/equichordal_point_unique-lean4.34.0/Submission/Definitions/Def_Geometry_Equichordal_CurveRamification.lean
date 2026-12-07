import Mathlib.Topology.Basic

open Topology Filter Set

namespace Geometry.Equichordal

/-- The points where a map is not injective on any neighborhood. For nonconstant
holomorphic maps of complex curves, these are precisely its ramification points. -/
def ramificationLocus {M N : Type*} [TopologicalSpace M] (f : M → N) : Set M :=
  {x | ¬ ∃ U ∈ 𝓝 x, InjOn f U}

/-- The values of a map attained at its ramification points. -/
def branchLocus {M N : Type*} [TopologicalSpace M] (f : M → N) : Set N :=
  f '' ramificationLocus f

end Geometry.Equichordal
