/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in `Submission/ThirdParty/LeanPool/LICENSE`.
-/
import Submission.SurfaceC1Atlas
import Submission.ThirdParty.LeanPool.ClassificationOfSurfaces.Triangulation

/-!
# Boundary-regular finite triangulations of compact surface components

The vendored Radó--Moise construction proves more than its public absolute-triangulation
endpoint records: throughout the finite chart induction it preserves the fact that the ambient
manifold boundary is a simplicial face in every triangle.  This file retains that certificate at
the final induction stage.  It is the finite input for the relative collapse, where incoming
boundary faces must remain fixed.
-/

open scoped Manifold

namespace Submission

open Set
open LeanEval.Topology.ClassificationOfSurfaces
open ComplexCoordinateDisk

namespace BoundaryRegularTriangulation

open Moise

namespace AmbientC1HalfPlaneAtlas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {s : Set X} (A : Submission.AmbientC1HalfPlaneAtlas X s)

/-- For the atlas induced by ambient half-plane charts, mathlib's intrinsic manifold boundary
is exactly the ambient frontier of the carrier.  This is the bridge between the Radó--Moise
boundary-face certificate and the incoming/outgoing frontiers of an exhaustion layer. -/
theorem isBoundaryPoint_iff_ambient_frontier (p : s) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) s := A.chartedSpace
    (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint p ↔
      p.1 ∈ frontier s := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) s := A.chartedSpace
  rw [InvarianceOfDomain.isBoundaryPoint_iff_any_chart
    (modelWithCornersEuclideanHalfSpace 2)
    (f := A.subtypeChart p) (A.mem_subtypeChart_source p)]
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  have himage := (A.isImage p).frontier.apply_mem_iff (A.mem_source p)
  rw [frontier_coordinateHalfPlane] at himage
  have hcoordinate := A.realProdModel_subtypeChart_apply p p
    (A.mem_subtypeChart_source p)
  change (0 : ℝ) = (A.subtypeChart p p).1 0 ↔ p.1 ∈ frontier s
  change ((A.chart p).toOpenPartialHomeomorph p.1).1 = 0 ↔
    p.1 ∈ frontier s at himage
  have hfst :
      (A.subtypeChart p p).1 0 =
        ((A.chart p).toOpenPartialHomeomorph p.1).1 := by
    exact congrArg Prod.fst hcoordinate
  rw [hfst]
  simpa only [eq_comm] using himage

end AmbientC1HalfPlaneAtlas

variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]

/-- The terminal Radó induction object, before forgetting its boundary-face certificate. -/
theorem exists_radoInvariant_univ :
    ∃ T : PartialTriangulation S,
      RadoInvariant T Set.univ ∧ T.support = Set.univ := by
  classical
  obtain ⟨m, charts, hcover, hfaithful⟩ := moise_finite_chart_cover S
  have hrec : ∀ k : ℕ,
      ∃ T : PartialTriangulation S,
        RadoInvariant T
          (⋃ i : Fin m, ⋃ (_ : (i : ℕ) < k), (charts i).core) := by
    intro k
    induction k with
    | zero =>
        refine ⟨PartialTriangulation.empty S, ?_⟩
        have hempty :
            (⋃ i : Fin m, ⋃ (_ : (i : ℕ) < 0), (charts i).core) =
              (∅ : Set S) := by
          simp
        rw [hempty]
        exact radoInvariant_empty S
    | succ k ih =>
        rcases ih with ⟨T, hT⟩
        by_cases hk : k < m
        · obtain ⟨T', hT'⟩ :=
            moise_induction_step S (charts ⟨k, hk⟩)
              (hfaithful ⟨k, hk⟩) hT
          refine ⟨T', ?_⟩
          have hunion :
              (⋃ i : Fin m, ⋃ (_ : (i : ℕ) < k + 1), (charts i).core) =
                (⋃ i : Fin m, ⋃ (_ : (i : ℕ) < k), (charts i).core) ∪
                  (charts ⟨k, hk⟩).core := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨i, hik, hx⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik | hik
              · exact Or.inl ⟨i, hik, hx⟩
              · refine Or.inr ?_
                have hi : i = ⟨k, hk⟩ := Fin.ext hik
                rwa [← hi]
            · rintro (⟨i, hik, hx⟩ | hx)
              · exact ⟨i, Nat.lt_succ_of_lt hik, hx⟩
              · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hx⟩
          rw [hunion]
          exact hT'
        · refine ⟨T, ?_⟩
          have hstable :
              (⋃ i : Fin m, ⋃ (_ : (i : ℕ) < k + 1), (charts i).core) =
                (⋃ i : Fin m, ⋃ (_ : (i : ℕ) < k), (charts i).core) := by
            ext x
            simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨i, _hik, hx⟩
              have hik : (i : ℕ) < k := by
                have hi := i.isLt
                omega
              exact ⟨i, hik, hx⟩
            · rintro ⟨i, hik, hx⟩
              exact ⟨i, Nat.lt_succ_of_lt hik, hx⟩
          rw [hstable]
          exact hT
  obtain ⟨T, hT⟩ := hrec m
  have hall :
      (⋃ i : Fin m, ⋃ (_ : (i : ℕ) < m), (charts i).core) =
        (Set.univ : Set S) := by
    rw [← hcover]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, -, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨i, i.isLt, hx⟩
  have hsupport : T.support = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hall]
    exact hT.coresCovered
  refine ⟨T, ?_, hsupport⟩
  rwa [hall] at hT

/-- A finite embedded surface triangulation together with the exact certificates used by the
relative-collapse construction. -/
structure Data where
  /-- The finite embedded triangle family. -/
  triangulation : PartialTriangulation S
  /-- The triangle family covers the whole compact surface. -/
  covers : triangulation.support = Set.univ
  /-- Every geometric edge has at most two incident triangles. -/
  edge_valence_le_two :
    ∀ e ∈ triangulation.edges,
      (triangulation.faces.filter fun t => e ⊆ t).card ≤ 2
  /-- In every triangle the manifold boundary is an exposed vertex or edge face. -/
  boundary_facewise_regular : triangulation.BoundaryFacewiseRegular
  /-- The dual graph of triangles is connected. -/
  dual_connected : triangulation.IsDualConnected

/-- Every compact connected surface in the half-space model has boundary-regular finite
triangulation data. -/
noncomputable def choice : Data S := by
  let T := Classical.choose (exists_radoInvariant_univ S)
  have hspec := Classical.choose_spec (exists_radoInvariant_univ S)
  have hT : RadoInvariant T Set.univ := hspec.1
  have hcover : T.support = Set.univ := hspec.2
  exact {
    triangulation := T
    covers := hcover
    edge_valence_le_two := hT.combSurface
    boundary_facewise_regular := hT.boundaryFacewiseRegular
    dual_connected := T.isDualConnected_of_support_eq_univ hcover }

end BoundaryRegularTriangulation

end Submission
