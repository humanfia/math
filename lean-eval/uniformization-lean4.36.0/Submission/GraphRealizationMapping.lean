/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in `Submission/ThirdParty/LeanPool/LICENSE`.
-/
import Submission.ThirdParty.LeanPool.FiniteGraphFundamentalGroup.Realization

noncomputable section


/-!
# Mapping a quiver realization by prescribed vertex images and edge paths

A map out of a one-dimensional quiver realization is determined by an image for each vertex and
a path for each total edge with the prescribed endpoint images.  The construction below is the
continuous quotient lift needed to map retained collapse graphs back into an earlier compact
surface stage.
-/

open Set Function
open FiniteGraphFreeGroup

namespace Submission

variable (V Y : Type*) [Quiver V] [TopologicalSpace Y]

/-- Cellwise data for a continuous map out of a quiver realization. -/
structure GraphRealizationMapping where
  vertexMap : V → Y
  edgePath : ∀ e : Quiver.Total V, Path (vertexMap e.left) (vertexMap e.right)

namespace GraphRealizationMapping

variable {V Y : Type*} [Quiver V] [TopologicalSpace Y]
  (M : GraphRealizationMapping V Y)

/-- The map on the disjoint union before endpoint gluing. -/
def preMap : graphRealizationPre V → Y :=
  Sum.elim
    (fun v => M.vertexMap (graphVertexUnderlying v))
    (fun z => M.edgePath (graphEdgeUnderlying z.1) z.2)

theorem continuous_preMap : Continuous M.preMap := by
  unfold preMap
  apply continuous_sumElim.mpr
  constructor
  · exact continuous_of_discreteTopology
  · apply continuous_sigma
    intro e
    exact (M.edgePath (graphEdgeUnderlying e)).continuous

theorem preMap_generator {x y : graphRealizationPre V}
    (h : graphRealizationGenerator x y) : M.preMap x = M.preMap y := by
  cases h with
  | source e => exact (M.edgePath e).source
  | target e => exact (M.edgePath e).target

theorem preMap_eqvGen {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    M.preMap x = M.preMap y := by
  induction h with
  | rel _ _ h => exact M.preMap_generator h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The induced continuous map on the endpoint quotient. -/
def map : graphRealization V → Y :=
  Quotient.lift M.preMap (fun _ _ h => M.preMap_eqvGen h)

theorem continuous_map : Continuous M.map :=
  M.continuous_preMap.quotient_lift (fun _ _ h => M.preMap_eqvGen h)

@[simp]
theorem map_vertex (v : V) : M.map (graphVertex v) = M.vertexMap v :=
  rfl

@[simp]
theorem map_edgePath (e : Quiver.Total V) (t : Set.Icc (0 : ℝ) 1) :
    M.map (graphEdgePath e t) = M.edgePath e t :=
  rfl

end GraphRealizationMapping

end Submission
