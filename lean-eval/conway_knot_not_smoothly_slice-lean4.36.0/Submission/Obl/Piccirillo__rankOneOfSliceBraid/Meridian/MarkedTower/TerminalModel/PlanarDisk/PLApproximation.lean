-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/PLApproximation.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/PLApproximation.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/PLApproximation.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/PLApproximation.lean.
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Adapted from LeanPool.ClassificationOfSurfaces, Moise/PLApproximation.lean.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan McCorvie, Jack McCarthy
-/

import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Common
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.GraphPolygonalization
import LeanPool.ClassificationOfSurfaces.Moise.FinitePLHomeomorph
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalCrosscut
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Anchors
import LeanPool.ClassificationOfSurfaces.Moise.FineSubdivision
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.NoRetraction
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies
import Mathlib.Analysis.Complex.Tietze
import Mathlib.CategoryTheory.Category.Init
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlaneCertificates

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel

open LeanEval.Topology.ClassificationOfSurfaces LeanEval.Topology.ClassificationOfSurfaces.Moise
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

noncomputable section

/-- Every closed triangle has an explicit polygonal presentation of its frontier. -/
theorem IsTriangle.exists_polygonalCircle {C : Set Plane} (hC : IsTriangle C) :
    ∃ J : PolygonalCircle, J.carrier = frontier C := by
  obtain ⟨p, hp, rfl⟩ := hC
  let E : Plane ≃ᵃ[ℝ] Plane :=
    triangleAffineEquiv standardTriangleVertex p
      standardTriangleVertex_affineIndependent hp
  have hedge : ∀ i : ZMod standardTriangleCircle.n,
      E '' standardTriangleCircle.edgeSegment i =
        segment ℝ (E (standardTriangleCircle.vertex i))
          (E (standardTriangleCircle.vertex (i + 1))) := by
    intro i
    exact image_segment ℝ E.toAffineMap _ _
  let J := standardTriangleCircle.mapEmbedding E E.injective.injOn hedge
  refine ⟨J, ?_⟩
  rw [show J.carrier = E '' standardTriangleCircle.carrier by
    exact standardTriangleCircle.mapEmbedding_carrier E E.injective.injOn hedge,
    standardTriangleCircle_carrier]
  change affineEquivHomeomorph E '' frontier
      (convexHull ℝ (Set.range standardTriangleVertex)) = _
  rw [(affineEquivHomeomorph E).image_frontier,
    show affineEquivHomeomorph E '' convexHull ℝ (Set.range standardTriangleVertex) =
        convexHull ℝ (Set.range p) by
      exact triangleAffineEquiv_image_convexHull standardTriangleVertex p
        standardTriangleVertex_affineIndependent hp]

/-- The topological interior of a full-dimensional plane simplex is its barycentric interior. -/
theorem interior_convexHull_fin3_eq_simplex_interior (p : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) :
    interior (convexHull ℝ (Set.range p)) =
      ({ points := p, independent := hp } : Affine.Simplex ℝ Plane 2).interior := by
  let b := planeAffineBasisOfTriple p hp
  let S : Affine.Simplex ℝ Plane 2 := { points := p, independent := hp }
  have hrange : Set.range (b : Fin 3 → Plane) = Set.range p := rfl
  rw [← hrange, interior_convexHull_affineBasis b]
  ext x
  simp only [Affine.Simplex.interior, Affine.Simplex.setInterior, Set.mem_ofPred_eq]
  constructor
  · intro hx
    let w : Fin 3 → ℝ := fun i => b.coord i x
    refine ⟨w, b.sum_coord_apply_eq_one x, ?_, ?_⟩
    · intro i
      have hi := hx i
      constructor
      · exact hi
      · have hsum := b.sum_coord_apply_eq_one x
        rw [Fin.sum_univ_three] at hsum
        have h0 := hx (0 : Fin 3)
        have h1 := hx (1 : Fin 3)
        have h2 := hx (2 : Fin 3)
        fin_cases i <;> dsimp [w] <;> nlinarith
    · exact b.affineCombination_coord_eq_self x
  · rintro ⟨w, hw, hwI, hwx⟩ i
    have hwx' : (Finset.univ.affineCombination ℝ p) w = x := by
      simpa [S] using hwx
    have hbp : (b : Fin 3 → Plane) = p := rfl
    rw [← hbp] at hwx'
    have hcoord := congrArg (b.coord i) hwx'.symm
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ i) hw] at hcoord
    exact hcoord ▸ (hwI i).1

/-- Every maximal face of a plane complex is a nondegenerate closed triangle. -/
theorem PlaneComplex.isTriangle_cellCarrier (K : PlaneComplex)
    {t : Finset K.Vertex} (ht : t ∈ K.cells) :
    IsTriangle (K.cellCarrier t) := by
  let T : K.toTriangleMesh.Triangle := ⟨t, ht⟩
  let q : Fin 3 → K.Vertex := K.toTriangleMesh.orderedVertex T
  let p : Fin 3 → Plane := K.position ∘ q
  refine ⟨p, K.toTriangleMesh.orderedVertex_affineIndependent T, ?_⟩
  rw [PlaneComplex.cellCarrier]
  congr 1
  change K.position '' (t : Set K.Vertex) = Set.range (K.position ∘ q)
  rw [Set.range_comp, show Set.range q = (t : Set K.Vertex) by
    exact K.toTriangleMesh.range_orderedVertex T]

/-- The frontier of a two-cell of a plane complex is covered facewise by its one-skeleton. -/
theorem PlaneComplex.frontier_cellCarrier_coveredBy_oneSkeleton (K : PlaneComplex)
    {t : Finset K.Vertex} (ht : t ∈ K.cells) :
    ∀ x ∈ frontier (K.cellCarrier t),
      ∃ s ∈ K.oneSkeleton.simplexes, x ∈ K.oneSkeleton.cellCarrier s ∧
        K.oneSkeleton.cellCarrier s ⊆ frontier (K.cellCarrier t) := by
  let T : K.toTriangleMesh.Triangle := ⟨t, ht⟩
  let q : Fin 3 → K.Vertex := K.toTriangleMesh.orderedVertex T
  let p : Fin 3 → Plane := K.position ∘ q
  have hp : AffineIndependent ℝ p := K.toTriangleMesh.orderedVertex_affineIndependent T
  let S : Affine.Simplex ℝ Plane 2 := { points := p, independent := hp }
  have hcell : K.cellCarrier t = S.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior S, PlaneComplex.cellCarrier]
    congr 1
    change K.position '' (t : Set K.Vertex) = Set.range (K.position ∘ q)
    rw [Set.range_comp, show Set.range q = (t : Set K.Vertex) by
      exact K.toTriangleMesh.range_orderedVertex T]
  have hfrontier : frontier (K.cellCarrier t) =
      ⋃ i : Fin 3, (S.faceOpposite i).closedInterior := by
    rw [hcell]
    have hclosed : IsClosed S.closedInterior := by
      rw [← Affine.Simplex.convexHull_eq_closedInterior S]
      exact (Set.finite_range p).isCompact_convexHull ℝ |>.isClosed
    rw [hclosed.frontier_eq,
      show interior S.closedInterior = S.interior by
        rw [← Affine.Simplex.convexHull_eq_closedInterior S]
        exact interior_convexHull_fin3_eq_simplex_interior p hp,
      S.closedInterior_sdiff_interior]
  intro x hx
  rw [hfrontier] at hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  let qe : Fin 3 ↪ K.Vertex :=
    ⟨q, K.toTriangleMesh.orderedVertex_injective T⟩
  let s : Finset K.Vertex := (Finset.univ.erase i).map qe
  have hsSub : s ⊆ t := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact K.toTriangleMesh.orderedVertex_mem T j
  have hscard : s.card = 2 := by
    change ((Finset.univ.erase i).map qe).card = 2
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hsK : s ∈ K.simplexes := K.down_closed t (K.mem_simplexes_of_mem_cells ht)
    s hsSub (Finset.card_pos.mp (by omega))
  have hsOne : s ∈ K.oneSkeleton.simplexes :=
    K.mem_oneSkeleton_simplexes.mpr ⟨hsK, hscard.le⟩
  have hface : (S.faceOpposite i).closedInterior = K.cellCarrier s := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior (S.faceOpposite i),
      PlaneComplex.cellCarrier, S.range_faceOpposite_points]
    congr 1
    ext z
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hji, rfl⟩
      refine ⟨q j, ?_, rfl⟩
      exact Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
      exact ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩
  refine ⟨s, hsOne, ?_, ?_⟩
  · change x ∈ K.cellCarrier s
    rwa [← hface]
  · change K.cellCarrier s ⊆ frontier (K.cellCarrier t)
    rw [← hface, hfrontier]
    exact Set.subset_iUnion (fun i : Fin 3 => (S.faceOpposite i).closedInterior) i

theorem PlaneComplex.frontier_cellCarrier_subset_oneSkeleton_support (K : PlaneComplex)
    {t : Finset K.Vertex} (ht : t ∈ K.cells) :
    frontier (K.cellCarrier t) ⊆ K.oneSkeleton.support := by
  intro x hx
  obtain ⟨s, hs, hxs, -⟩ := K.frontier_cellCarrier_coveredBy_oneSkeleton ht x hx
  exact K.oneSkeleton.cellCarrier_subset_support hs hxs

/-- Every point of a pure complex lies in a maximal triangle. -/
theorem PlaneComplex.exists_cell_of_mem_support (K : PlaneComplex) (hpure : K.IsPure2)
    {x : Plane} (hx : x ∈ K.support) :
    ∃ t ∈ K.cells, x ∈ K.cellCarrier t := by
  rw [PlaneComplex.support] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, htcard⟩,
    convexHull_mono (Set.image_mono hst) hxs⟩

/-- A vertex of a maximal triangle lies on its Euclidean frontier. -/
theorem PlaneComplex.position_mem_frontier_cellCarrier (K : PlaneComplex)
    {t : Finset K.Vertex} (ht : t ∈ K.cells) {v : K.Vertex} (hv : v ∈ t) :
    K.position v ∈ frontier (K.cellCarrier t) := by
  let T : K.toTriangleMesh.Triangle := ⟨t, ht⟩
  have hvCell : K.position v ∈ K.cellCarrier t :=
    subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  rw [(K.isCompact_cellCarrier t).isClosed.frontier_eq]
  refine ⟨hvCell, ?_⟩
  intro hvInterior
  let v' : K.toTriangleMesh.Vertex := v
  have hv' : v' ∈ T.1 := hv
  have hdisjoint :=
    K.toTriangleMesh.disjoint_interior_triangleCarrier_convexHull_of_subset_card_le_two
      T (s := {v'}) (by simpa only [Finset.singleton_subset_iff] using hv') (by simp)
  have hvSingleton : K.toTriangleMesh.position v' ∈ convexHull ℝ
      (K.toTriangleMesh.position '' (({v'} : Finset K.toTriangleMesh.Vertex) :
        Set K.toTriangleMesh.Vertex)) :=
    subset_convexHull ℝ _ ⟨v', by simp, rfl⟩
  exact Set.disjoint_left.mp hdisjoint hvInterior hvSingleton

/-- The convex hull of at most two vertices of a maximal triangle lies in its frontier. -/
theorem PlaneComplex.convexHull_position_subset_frontier_cellCarrier (K : PlaneComplex)
    {s t : Finset K.Vertex} (ht : t ∈ K.cells) (hst : s ⊆ t) (hscard : s.card ≤ 2) :
    convexHull ℝ (K.position '' (s : Set K.Vertex)) ⊆ frontier (K.cellCarrier t) := by
  let T : K.toTriangleMesh.Triangle := ⟨t, ht⟩
  let s' : Finset K.toTriangleMesh.Vertex := s
  have hs'T : s' ⊆ T.1 := hst
  have hs'card : s'.card ≤ 2 := hscard
  have hdisjoint :=
    K.toTriangleMesh.disjoint_interior_triangleCarrier_convexHull_of_subset_card_le_two
      T hs'T hs'card
  intro x hx
  rw [(K.isCompact_cellCarrier t).isClosed.frontier_eq]
  refine ⟨convexHull_mono (Set.image_mono hst) hx, ?_⟩
  intro hxInterior
  exact Set.disjoint_left.mp hdisjoint hxInterior hx

/-- A used complex vertex outside a maximal face is not geometrically contained in that face. -/
theorem PlaneComplex.position_not_mem_cellCarrier_of_not_mem (K : PlaneComplex)
    {t : Finset K.Vertex} (ht : t ∈ K.cells) {v : K.Vertex}
    (hvUsed : ({v} : Finset K.Vertex) ∈ K.simplexes) (hv : v ∉ t) :
    K.position v ∉ K.cellCarrier t := by
  intro hvCell
  have hvSingleton : K.position v ∈ K.cellCarrier ({v} : Finset K.Vertex) := by
    simp [PlaneComplex.cellCarrier]
  have hinter := K.face_inter ({v} : Finset K.Vertex) hvUsed t
    (K.mem_simplexes_of_mem_cells ht)
  have hempty : ({v} : Finset K.Vertex) ∩ t = ∅ := by simp [hv]
  have hp : K.position v ∈
      K.cellCarrier ({v} : Finset K.Vertex) ∩ K.cellCarrier t :=
    ⟨hvSingleton, hvCell⟩
  change K.position v ∈
    convexHull ℝ (K.position '' (({v} : Finset K.Vertex) : Set K.Vertex)) ∩
      convexHull ℝ (K.position '' (t : Set K.Vertex)) at hp
  rw [hinter, hempty] at hp
  simp at hp

/-- A graph face meets a maximal-cell frontier only over vertices shared with that cell. -/
theorem PlaneComplex.cellCarrier_inter_frontier_subset_sharedCarrier (K : PlaneComplex)
    {s t : Finset K.Vertex} (hs : s ∈ K.oneSkeleton.simplexes) (ht : t ∈ K.cells) :
    K.oneSkeleton.cellCarrier s ∩ frontier (K.cellCarrier t) ⊆
      K.cellCarrier (s ∩ t) := by
  rintro x ⟨hxs, hxFrontier⟩
  obtain ⟨u, hu, hxu, huFrontier⟩ :=
    K.frontier_cellCarrier_coveredBy_oneSkeleton ht x hxFrontier
  let uK : Finset K.Vertex := u
  have hsK : s ∈ K.simplexes := (K.mem_oneSkeleton_simplexes.mp hs).1
  have huK : uK ∈ K.simplexes := (K.mem_oneSkeleton_simplexes.mp hu).1
  have hxuK : x ∈ K.cellCarrier uK := hxu
  have huFrontierK : K.cellCarrier uK ⊆ frontier (K.cellCarrier t) := huFrontier
  have hinter := K.face_inter s hsK uK huK
  have hxInter : x ∈ K.cellCarrier (s ∩ uK) := by
    change x ∈ convexHull ℝ (K.position '' ((s ∩ uK : Finset K.Vertex) : Set K.Vertex))
    rw [← hinter]
    exact ⟨hxs, hxuK⟩
  have huSubT : uK ⊆ t := by
    by_contra hnot
    obtain ⟨w, hwu, hwnt⟩ := Finset.not_subset.mp hnot
    have hwCarrier : K.position w ∈ K.cellCarrier uK :=
      subset_convexHull ℝ _ ⟨w, hwu, rfl⟩
    have hwFrontier := huFrontierK hwCarrier
    have hwCell : K.position w ∈ K.cellCarrier t :=
      (K.isCompact_cellCarrier t).isClosed.frontier_subset hwFrontier
    have hwFace : ({w} : Finset K.Vertex) ∈ K.simplexes :=
      K.down_closed uK huK {w} (by simpa using hwu) (Finset.singleton_nonempty w)
    exact K.position_not_mem_cellCarrier_of_not_mem ht hwFace hwnt hwCell
  have hsub : s ∩ uK ⊆ s ∩ t := by
    intro v hv
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hv).1, huSubT (Finset.mem_inter.mp hv).2⟩
  exact convexHull_mono (Set.image_mono hsub) hxInter

/-- Removing from a graph face the carrier of its vertices shared with a maximal triangle leaves
a preconnected set.  In dimension one this is a point, a segment, or a half-open segment. -/
theorem PlaneComplex.isPreconnected_cellCarrier_sdiff_sharedCarrier (K : PlaneComplex)
    {s t : Finset K.Vertex} (hs : s ∈ K.oneSkeleton.simplexes) (_ : t ∈ K.cells)
    (hnot : ¬s ⊆ t) :
    IsPreconnected (K.oneSkeleton.cellCarrier s \ K.cellCarrier (s ∩ t)) := by
  have hspos : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem s
    (K.mem_oneSkeleton_simplexes.mp hs).1)
  have hsle : s.card ≤ 2 := (K.mem_oneSkeleton_simplexes.mp hs).2
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with hsone | hstwo
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsone
    have hv : v ∉ t := by simpa using hnot
    have hinter : ({v} : Finset K.Vertex) ∩ t = ∅ := by simp [hv]
    rw [hinter]
    simp only [PlaneComplex.cellCarrier, Finset.coe_empty,
      Set.image_empty, convexHull_empty, Set.sdiff_empty]
    exact (convex_convexHull ℝ _).isPreconnected
  · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hstwo
    have hpq : K.position v ≠ K.position w := K.position_injective.ne hvw
    by_cases hv : v ∈ t
    · have hw : w ∉ t := by
        intro hw
        apply hnot
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have himage : K.position '' (({v, w} : Finset K.Vertex) : Set K.Vertex) =
          {K.position v, K.position w} := by ext z; simp
      have hset : K.oneSkeleton.cellCarrier ({v, w} : Finset K.Vertex) \
          K.cellCarrier (({v, w} : Finset K.Vertex) ∩ t) =
          AffineMap.lineMap (K.position v) (K.position w) '' Set.Ioc (0 : ℝ) 1 := by
        rw [show ({v, w} : Finset K.Vertex) ∩ t = {v} by ext z; simp [hv, hw]]
        rw [show K.oneSkeleton.cellCarrier ({v, w} : Finset K.Vertex) =
            segment ℝ (K.position v) (K.position w) by
          change convexHull ℝ (K.position '' (({v, w} : Finset K.Vertex) : Set K.Vertex)) = _
          rw [himage, convexHull_pair],
          show K.cellCarrier ({v} : Finset K.Vertex) = {K.position v} by
            simp [PlaneComplex.cellCarrier], segment_eq_image_lineMap]
        ext x
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hne⟩
          refine ⟨a, ⟨?_, ha.2⟩, rfl⟩
          have ha0 : a ≠ 0 := by
            intro ha0
            apply hne
            simp [ha0]
          exact lt_of_le_of_ne ha.1 (Ne.symm ha0)
        · rintro ⟨a, ha, rfl⟩
          refine ⟨⟨a, ⟨ha.1.le, ha.2⟩, rfl⟩, ?_⟩
          simp only [Set.mem_singleton_iff]
          intro heq
          have heq' : AffineMap.lineMap (K.position v) (K.position w) a =
              AffineMap.lineMap (K.position v) (K.position w) (0 : ℝ) := by
            calc
              _ = K.position v := heq
              _ = _ := by simp
          exact ha.1.ne' (AffineMap.lineMap_injective ℝ hpq heq')
      rw [hset]
      let line : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap (K.position v) (K.position w)
      exact (convex_Ioc (0 : ℝ) 1).isPreconnected.image line
        line.continuous_of_finiteDimensional.continuousOn
    · by_cases hw : w ∈ t
      · have hset : K.oneSkeleton.cellCarrier ({v, w} : Finset K.Vertex) \
            K.cellCarrier (({v, w} : Finset K.Vertex) ∩ t) =
            AffineMap.lineMap (K.position v) (K.position w) '' Set.Ico (0 : ℝ) 1 := by
          have himage : K.position '' (({v, w} : Finset K.Vertex) : Set K.Vertex) =
              {K.position v, K.position w} := by ext z; simp
          rw [show ({v, w} : Finset K.Vertex) ∩ t = {w} by ext z; simp [hv, hw]]
          rw [show K.oneSkeleton.cellCarrier ({v, w} : Finset K.Vertex) =
              segment ℝ (K.position v) (K.position w) by
            change convexHull ℝ (K.position '' (({v, w} : Finset K.Vertex) : Set K.Vertex)) = _
            rw [himage, convexHull_pair],
            show K.cellCarrier ({w} : Finset K.Vertex) = {K.position w} by
              simp [PlaneComplex.cellCarrier], segment_eq_image_lineMap]
          ext x
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, hne⟩
            refine ⟨a, ⟨ha.1, ?_⟩, rfl⟩
            have ha1 : a ≠ 1 := by
              intro ha1
              apply hne
              simp [ha1]
            exact lt_of_le_of_ne ha.2 ha1
          · rintro ⟨a, ha, rfl⟩
            refine ⟨⟨a, ⟨ha.1, ha.2.le⟩, rfl⟩, ?_⟩
            simp only [Set.mem_singleton_iff]
            intro heq
            have heq' : AffineMap.lineMap (K.position v) (K.position w) a =
                AffineMap.lineMap (K.position v) (K.position w) (1 : ℝ) := by
              calc
                _ = K.position w := heq
                _ = _ := by simp
            exact ha.2.ne (AffineMap.lineMap_injective ℝ hpq heq')
        rw [hset]
        let line : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap (K.position v) (K.position w)
        exact (convex_Ico (0 : ℝ) 1).isPreconnected.image line
          line.continuous_of_finiteDimensional.continuousOn
      · have hinter : ({v, w} : Finset K.Vertex) ∩ t = ∅ := by ext z; simp [hv, hw]
        rw [hinter]
        simp only [PlaneComplex.cellCarrier, Finset.coe_empty,
          Set.image_empty, convexHull_empty, Set.sdiff_empty]
        exact (convex_convexHull ℝ _).isPreconnected

/-- Refine a polygonal presentation of a complex support so that every used complex vertex is
an explicit polygon vertex. -/
theorem PolygonalCircle.exists_refinement_containing_complex_vertices
    (J : PolygonalCircle) (K : PlaneComplex) (hsupport : K.support = J.carrier)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support) :
    ∃ J' : PolygonalCircle, J'.carrier = J.carrier ∧
      ∀ v : K.Vertex, J'.IsVertexPoint (K.position v) := by
  let F : Finset Plane := Finset.univ.image K.position
  have hF : ∀ p ∈ F, p ∈ J.carrier := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    rw [← hsupport]
    exact hvertex v
  obtain ⟨J', hcarrier, hvertices⟩ := J.exists_refinement_vertices F hF
  refine ⟨J', hcarrier, fun v => hvertices (K.position v) ?_⟩
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

/-- If every vertex of a graph complex supported on a polygon is among the polygon vertices,
then each polygon edge lies in a single graph face. -/
theorem PlaneComplex.exists_face_containing_polygon_edge
    (K : PlaneComplex) (J : PolygonalCircle)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (hsupport : K.support = J.carrier)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ J.carrier →
      J.IsVertexPoint (K.position v))
    (i : ZMod J.n) :
    ∃ s ∈ K.simplexes, J.edgeSegment i ⊆ K.cellCarrier s := by
  let P := J.vertex i
  let Q := J.vertex (i + 1)
  let m := AffineMap.lineMap P Q (1 / 2 : ℝ)
  have hPQ : P ≠ Q := J.adjacent_ne i
  have hmOpen : m ∈ openSegment ℝ P Q := by
    exact lineMap_mem_openSegment ℝ P Q (by constructor <;> norm_num)
  have hmEdge : m ∈ J.edgeSegment i :=
    openSegment_subset_segment ℝ P Q hmOpen
  have hmSupport : m ∈ K.support := by
    rw [hsupport]
    exact J.edgeSegment_subset_carrier i hmEdge
  rw [PlaneComplex.support] at hmSupport
  simp only [Set.mem_iUnion] at hmSupport
  obtain ⟨s, hs, hms⟩ := hmSupport
  have hm_ne_left : m ≠ P := by
    intro h
    rw [h] at hmOpen
    exact hPQ ((left_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hmOpen)
  have hm_ne_right : m ≠ Q := by
    intro h
    rw [h] at hmOpen
    exact hPQ ((right_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hmOpen)
  have hm_ne_vertex (v : K.Vertex) : m ≠ K.position v := by
    intro hmv
    have hvEdge : K.position v ∈ J.edgeSegment i := by
      rw [← hmv]
      exact hmEdge
    rcases (hvertex v (J.edgeSegment_subset_carrier i hvEdge)).mem_edgeSegment_iff i |>.mp
      hvEdge with hv | hv
    · exact hm_ne_left (hmv.trans hv)
    · exact hm_ne_right (hmv.trans hv)
  have hscard : s.card = 2 := by
    have hspos : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem s hs)
    have hsle := hgraph s hs
    have hone_or_two : s.card = 1 ∨ s.card = 2 := by omega
    rcases hone_or_two with hone | htwo
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      have hmv : m = K.position v := by
        simpa [PlaneComplex.cellCarrier] using hms
      exact (hm_ne_vertex v hmv).elim
    · exact htwo
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hscard
  let A := K.position v
  let B := K.position w
  have hAB : A ≠ B := by
    intro h
    exact hvw (K.position_injective (by simpa [A, B] using h))
  have himage : K.position '' (({v, w} : Finset K.Vertex) : Set K.Vertex) =
      ({K.position v, K.position w} : Set Plane) := by
    ext x
    simp
  have hmABSegment : m ∈ segment ℝ A B := by
    simpa only [PlaneComplex.cellCarrier, himage, convexHull_pair, A, B] using hms
  have hmAB : m ∈ openSegment ℝ A B := by
    rw [← insert_endpoints_openSegment] at hmABSegment
    rcases hmABSegment with h | h | h
    · exact (hm_ne_vertex v (by simpa [A] using h)).elim
    · exact (hm_ne_vertex w (by simpa [B] using h)).elim
    · exact h
  have hbaseAB : segment ℝ A B ⊆ J.carrier := by
    rw [← hsupport]
    simpa only [PlaneComplex.cellCarrier, himage, convexHull_pair, A, B] using
      (K.cellCarrier_subset_support hs)
  obtain ⟨y, hym, hyEdge, hyAB⟩ :=
    J.exists_second_basePoint_of_edge_inter_openSegment hAB hbaseAB hmEdge hmAB
  have hmPQline : m ∈ affineSpan ℝ ({P, Q} : Set Plane) :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨1 / 2, rfl⟩
  have hyPQline : y ∈ affineSpan ℝ ({P, Q} : Set Plane) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    rw [PolygonalCircle.edgeSegment, segment_eq_image_lineMap] at hyEdge
    obtain ⟨r, -, hry⟩ := hyEdge
    exact ⟨r, by simpa [P, Q] using hry⟩
  have hmABline : m ∈ affineSpan ℝ ({A, B} : Set Plane) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    rw [openSegment_eq_image_lineMap] at hmAB
    exact ⟨hmAB.choose, hmAB.choose_spec.2⟩
  have hyABline : y ∈ affineSpan ℝ ({A, B} : Set Plane) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    rw [segment_eq_image_lineMap] at hyAB
    obtain ⟨r, -, hry⟩ := hyAB
    exact ⟨r, hry⟩
  have hlinePQ : affineSpan ℝ ({m, y} : Set Plane) =
      affineSpan ℝ ({P, Q} : Set Plane) :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hmPQline hyPQline hym.symm
  have hlineAB : affineSpan ℝ ({m, y} : Set Plane) =
      affineSpan ℝ ({A, B} : Set Plane) :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hmABline hyABline hym.symm
  have hABlinePQ : affineSpan ℝ ({A, B} : Set Plane) =
      affineSpan ℝ ({P, Q} : Set Plane) := hlineAB.symm.trans hlinePQ
  have hAline : A ∈ affineSpan ℝ ({P, Q} : Set Plane) := by
    rw [← hABlinePQ]
    exact subset_affineSpan ℝ ({A, B} : Set Plane) (by simp)
  have hBline : B ∈ affineSpan ℝ ({P, Q} : Set Plane) := by
    rw [← hABlinePQ]
    exact subset_affineSpan ℝ ({A, B} : Set Plane) (by simp)
  have hAoutside : A ∉ openSegment ℝ P Q := by
    intro hAopen
    have hAedge : A ∈ J.edgeSegment i :=
      openSegment_subset_segment ℝ P Q hAopen
    rcases (hvertex v (J.edgeSegment_subset_carrier i hAedge)).mem_edgeSegment_iff i |>.mp
      hAedge with hA | hA
    · have hA' : A = P := by simpa [A, P] using hA
      rw [hA'] at hAopen
      exact hPQ ((left_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hAopen)
    · have hA' : A = Q := by simpa [A, Q] using hA
      rw [hA'] at hAopen
      exact hPQ ((right_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hAopen)
  have hBoutside : B ∉ openSegment ℝ P Q := by
    intro hBopen
    have hBedge : B ∈ J.edgeSegment i :=
      openSegment_subset_segment ℝ P Q hBopen
    rcases (hvertex w (J.edgeSegment_subset_carrier i hBedge)).mem_edgeSegment_iff i |>.mp
      hBedge with hB | hB
    · have hB' : B = P := by simpa [B, P] using hB
      rw [hB'] at hBopen
      exact hPQ ((left_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hBopen)
    · have hB' : B = Q := by simpa [B, Q] using hB
      rw [hB'] at hBopen
      exact hPQ ((right_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hBopen)
  refine ⟨{v, w}, hs, ?_⟩
  simpa only [PolygonalCircle.edgeSegment, P, Q, PlaneComplex.cellCarrier,
    himage, convexHull_pair, A, B] using
      segment_subset_of_midpoint_mem_openSegment hPQ hAline hBline hmAB
        hAoutside hBoutside

/-- A facewise-affine embedding of a graph complex supported on a polygon transports that
polygon to a polygon whose carrier is the exact image. -/
theorem PolygonalCircle.exists_mapEmbedding_of_affineOn_complex
    (J : PolygonalCircle) (K : PlaneComplex)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (hsupport : K.support = J.carrier)
    (hvertex : ∀ v : K.Vertex, J.IsVertexPoint (K.position v))
    {f : Plane → Plane} (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    ∃ J' : PolygonalCircle, J'.carrier = f '' J.carrier := by
  have hinjJ : Set.InjOn f J.carrier := by simpa [← hsupport] using hinj
  have hedge : ∀ i : ZMod J.n,
      f '' J.edgeSegment i =
        segment ℝ (f (J.vertex i)) (f (J.vertex (i + 1))) := by
    intro i
    obtain ⟨s, hs, his⟩ :=
      K.exists_face_containing_polygon_edge J hgraph hsupport (fun v _ => hvertex v) i
    exact (haffine s hs).image_segment his
  let J' := J.mapEmbedding f hinjJ hedge
  exact ⟨J', J.mapEmbedding_carrier f hinjJ hedge⟩

/-- The image of a polygon under a PL embedding of its carrier is again a polygon. -/
theorem PolygonalCircle.exists_image_of_isPLOnSet_embedding (J : PolygonalCircle)
    {f : Plane → Plane} (hpl : IsPLOnSet J.carrier f)
    (hinj : Set.InjOn f J.carrier) :
    ∃ J' : PolygonalCircle, J'.carrier = f '' J.carrier := by
  obtain ⟨K, hKsupport, L, hLK, hLaffine⟩ := hpl
  let A : PlaneComplex := PlaneComplex.active L
  have hAsupport : A.support = J.carrier := by
    change (PlaneComplex.active L).support = J.carrier
    rw [L.active_support, hLK.1, hKsupport]
  have hAgraph : ∀ s ∈ A.simplexes, s.card ≤ 2 := by
    intro s hs
    exact A.card_le_two_of_support_eq_frontier J.isCompact_closedRegion.isClosed
      (hAsupport.trans J.frontier_closedRegion.symm) hs
  have hAvertex : ∀ v : A.Vertex, A.position v ∈ A.support := by
    intro v
    change L.position v.1 ∈ (PlaneComplex.active L).support
    rw [L.active_support]
    exact v.2
  have hAaffine : ∀ s ∈ A.simplexes, IsAffineOn f (A.cellCarrier s) := by
    intro s hs
    exact (L.active_cellCarrier s).symm ▸
      hLaffine (s.map L.activeEmbedding) (L.mem_activeSimplexes.mp hs)
  obtain ⟨R, hRcarrier, hRvertices⟩ :=
    J.exists_refinement_containing_complex_vertices A hAsupport hAvertex
  have hARsupport : A.support = R.carrier := hAsupport.trans hRcarrier.symm
  obtain ⟨R', hR'image⟩ := R.exists_mapEmbedding_of_affineOn_complex A hAgraph
    hARsupport (fun v => hRvertices v) (by rw [hAsupport]; exact hinj) hAaffine
  exact ⟨R', by rw [hR'image, hRcarrier]⟩

/-- A connected set mapped off a polygon lies in its exterior as soon as one image point does.
This is the component argument used implicitly in Moise's proof of Chapter 6, Theorem 3. -/
theorem PolygonalCircle.mapsTo_exteriorRegion_of_isPreconnected (J : PolygonalCircle)
    {X : Type*} [TopologicalSpace X] {A : Set X} {f : X → Plane}
    (hA : IsPreconnected A)
    (hf : ContinuousOn f A) (hoff : Set.MapsTo f A J.carrierᶜ)
    (hexterior : ∃ x ∈ A, f x ∈ J.exteriorRegion) :
    Set.MapsTo f A J.exteriorRegion := by
  have himagePreconnected : IsPreconnected (f '' A) := hA.image f hf
  have himageSubset : f '' A ⊆ J.interiorRegion ∪ J.exteriorRegion := by
    rw [J.interior_union_exterior]
    exact Set.image_subset_iff.mpr hoff
  obtain ⟨x, hxA, hxExterior⟩ := hexterior
  have hwitness : (f '' A ∩ J.exteriorRegion).Nonempty :=
    ⟨f x, ⟨x, hxA, rfl⟩, hxExterior⟩
  have hsub := himagePreconnected.subset_right_of_subset_union
    J.isOpen_interiorRegion J.isOpen_exteriorRegion
    J.disjoint_interior_exterior himageSubset hwitness
  exact Set.image_subset_iff.mp hsub

/-- Two polygonal disks have disjoint interiors if each boundary avoids the other interior and
the boundaries are genuinely different.  If the interiors met, connectedness would force one
bounded complementary component into the other; taking closures would then force every point of
its boundary into the other closed disk. -/
theorem PolygonalCircle.disjoint_interiorRegion_of_boundary_avoidance
    (J₁ J₂ : PolygonalCircle)
    (h₁₂ : Disjoint J₁.carrier J₂.interiorRegion)
    (h₂₁ : Disjoint J₂.carrier J₁.interiorRegion)
    (hdifferent : ∃ p ∈ J₂.carrier, p ∉ J₁.carrier) :
    Disjoint J₁.interiorRegion J₂.interiorRegion := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hJ₂off : J₂.interiorRegion ⊆ J₁.carrierᶜ := by
    intro y hy
    exact fun hyCarrier => Set.disjoint_left.mp h₁₂ hyCarrier hy
  have hJ₂split : J₂.interiorRegion ⊆ J₁.interiorRegion ∪ J₁.exteriorRegion := by
    rw [J₁.interior_union_exterior]
    exact hJ₂off
  have hJ₂inside : J₂.interiorRegion ⊆ J₁.interiorRegion :=
    J₂.isConnected_interiorRegion.isPreconnected.subset_left_of_subset_union
      J₁.isOpen_interiorRegion J₁.isOpen_exteriorRegion
      J₁.disjoint_interior_exterior hJ₂split ⟨x, hx₂, hx₁⟩
  have hclosedSubset : J₂.closedRegion ⊆ J₁.closedRegion :=
    closure_mono hJ₂inside
  obtain ⟨p, hp₂, hpnot₁⟩ := hdifferent
  have hpClosed₂ : p ∈ J₂.closedRegion := by
    rw [J₂.closedRegion_eq_union]
    exact Or.inr hp₂
  have hpClosed₁ := hclosedSubset hpClosed₂
  rw [J₁.closedRegion_eq_union] at hpClosed₁
  rcases hpClosed₁ with hpInterior₁ | hpCarrier₁
  · exact Set.disjoint_left.mp h₂₁ hp₂ hpInterior₁
  · exact hpnot₁ hpCarrier₁

/-- The bounded region of a polygon lies in every closed ball containing its boundary. -/
theorem PolygonalCircle.closedRegion_subset_closedBall_of_carrier_subset
    (J : PolygonalCircle) {c : Plane} {r : ℝ}
    (hcarrier : J.carrier ⊆ Metric.closedBall c r) :
    J.closedRegion ⊆ Metric.closedBall c r := by
  have hr : 0 ≤ r := by
    have hv := hcarrier (J.vertex_mem_carrier 0)
    exact (dist_nonneg.trans (Metric.mem_closedBall.mp hv))
  have hinterior : J.interiorRegion ⊆ Metric.closedBall c r := by
    intro x hx
    rw [Metric.mem_closedBall]
    by_contra hnot
    have hdist : r < dist x c := lt_of_not_ge hnot
    let line : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap c x
    let ray : Set Plane := line '' Set.Ici (1 : ℝ)
    have hxRay : x ∈ ray := by
      refine ⟨1, Set.mem_Ici.mpr le_rfl, ?_⟩
      simp [line]
    have hrayPreconnected : IsPreconnected ray := by
      have hlineContinuous : ContinuousOn line (Set.Ici (1 : ℝ)) :=
        line.continuous_of_finiteDimensional.continuousOn
      exact (convex_Ici (1 : ℝ)).isPreconnected.image line hlineContinuous
    have hrayOff : ray ⊆ J.carrierᶜ := by
      rintro y ⟨t, ht, rfl⟩ hyCarrier
      have hyt := hcarrier hyCarrier
      rw [Metric.mem_closedBall] at hyt
      have ht0 : 0 ≤ t := le_trans (by norm_num) ht
      have hdformula : dist (AffineMap.lineMap c x t) c = t * dist x c := by
        rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht0, dist_comm c x]
      rw [hdformula] at hyt
      have hdle : dist x c ≤ t * dist x c :=
        by simpa using mul_le_mul_of_nonneg_right ht (dist_nonneg : 0 ≤ dist x c)
      exact (not_lt_of_ge (hdle.trans hyt)) hdist
    have hraySplit : ray ⊆ J.interiorRegion ∪ J.exteriorRegion := by
      rw [J.interior_union_exterior]
      exact hrayOff
    have hrayInside : ray ⊆ J.interiorRegion :=
      hrayPreconnected.subset_left_of_subset_union
        J.isOpen_interiorRegion J.isOpen_exteriorRegion
        J.disjoint_interior_exterior hraySplit ⟨x, hxRay, hx⟩
    obtain ⟨R, hR⟩ := J.isBounded_interiorRegion.subset_closedBall c
    let d := dist x c
    have hd : 0 < d := lt_of_le_of_lt hr hdist
    let t : ℝ := (|R| + 1) / d + 1
    have ht : 1 ≤ t := by
      dsimp [t]
      have : 0 ≤ (|R| + 1) / d := div_nonneg (by positivity) hd.le
      linarith
    let y := AffineMap.lineMap c x t
    have hyRay : y ∈ ray := ⟨t, Set.mem_Ici.mpr ht, rfl⟩
    have hyBound := hR (hrayInside hyRay)
    rw [Metric.mem_closedBall] at hyBound
    have hydist : dist y c = t * d := by
      dsimp [y, d]
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) ht),
        dist_comm c x]
    rw [hydist] at hyBound
    have hRabs : R ≤ |R| := le_abs_self R
    dsimp [t] at hyBound
    field_simp [hd.ne'] at hyBound
    nlinarith
  rw [J.closedRegion_eq_union]
  exact Set.union_subset hinterior hcarrier

/-- A polygonal boundary with a continuous filling avoiding `p` has `p` on its unbounded side.

If `p` were inside the polygon, polygonal Schoenflies straightens its closed region to a
triangle. Radial projection from the image of `p`, followed by the inverse boundary
homeomorphism, would retract the source triangle onto its frontier, contradicting
`IsTriangle.no_retraction`. -/
theorem PolygonalCircle.mem_exteriorRegion_of_continuous_extension
    (J : PolygonalCircle) {C : Set Plane} (hC : IsTriangle C)
    {b F : Plane → Plane} {p : Plane}
    (hbcont : ContinuousOn b (frontier C))
    (hbinj : Set.InjOn b (frontier C))
    (hbimage : b '' frontier C = J.carrier)
    (hFcont : ContinuousOn F C)
    (hFeq : Set.EqOn F b (frontier C))
    (hpavoid : p ∉ F '' C) :
    p ∈ J.exteriorRegion := by
  have hCclosed : IsClosed C := hC.isCompact.isClosed
  have hpCarrier : p ∉ J.carrier := by
    intro hp
    rw [← hbimage] at hp
    obtain ⟨x, hx, hbx⟩ := hp
    apply hpavoid
    refine ⟨x, hCclosed.frontier_subset hx, ?_⟩
    rw [hFeq hx, hbx]
  have hpComplement : p ∈ J.carrierᶜ := hpCarrier
  rw [← J.interior_union_exterior] at hpComplement
  rcases hpComplement with hpInterior | hpExterior
  swap
  · exact hpExterior
  obtain ⟨straight, -, ⟨⟨D, hD, hboundary, hregion⟩, -⟩⟩ :=
    J.polygonal_schoenflies_rel Set.univ isOpen_univ (Set.subset_univ _)
  let q := straight p
  have hpClosedInterior : p ∈ interior J.closedRegion := by
    rwa [J.interior_closedRegion]
  have hqInterior : q ∈ interior D := by
    change straight p ∈ interior D
    rw [← hregion, ← straight.image_interior]
    exact ⟨p, hpClosedInterior, rfl⟩
  obtain ⟨R, hRcont, hRfix⟩ :=
    exists_radial_retraction_to_frontier hD.convex hD.isCompact.isBounded hqInterior
  let bD : frontier C → frontier D := fun x =>
    ⟨straight (b x.1), by
      rw [← hboundary, ← hbimage]
      exact ⟨b x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
  have hbDcont : Continuous bD := by
    apply Continuous.subtype_mk
    exact straight.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp hbcont)
  have hbDinj : Function.Injective bD := by
    intro x y hxy
    apply Subtype.ext
    apply hbinj x.2 y.2
    exact straight.injective (congrArg Subtype.val hxy)
  have hbDsurj : Function.Surjective bD := by
    intro y
    have hyImage : y.1 ∈ straight '' J.carrier := hboundary.symm ▸ y.2
    obtain ⟨z, hzCarrier, hzy⟩ := hyImage
    have hzImage : z ∈ b '' frontier C := hbimage.symm ▸ hzCarrier
    obtain ⟨x, hx, hbx⟩ := hzImage
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change straight (b x) = y.1
    rw [hbx, hzy]
  have hfrontierCompact : IsCompact (frontier C) :=
    hC.isCompact.of_isClosed_subset isClosed_frontier hCclosed.frontier_subset
  let : CompactSpace (frontier C) :=
    isCompact_iff_compactSpace.mp hfrontierCompact
  let bHomeo : frontier C ≃ₜ frontier D :=
    (hbDcont.isClosedEmbedding hbDinj).isEmbedding.toHomeomorphOfSurjective hbDsurj
  let toPunctured : C → {x : Plane // x ≠ q} := fun x =>
    ⟨straight (F x.1), fun heq => by
      have hFp : F x.1 = p := straight.injective heq
      exact hpavoid ⟨x.1, x.2, hFp⟩⟩
  have htoPunctured : Continuous toPunctured := by
    apply Continuous.subtype_mk
    exact straight.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp hFcont)
  let r : C → frontier C := fun x => bHomeo.symm (R (toPunctured x))
  have hrcont : Continuous r :=
    bHomeo.symm.continuous.comp (hRcont.comp htoPunctured)
  have hrfix : ∀ z : frontier C,
      r ⟨z.1, hCclosed.frontier_subset z.2⟩ = z := by
    intro z
    have hto : toPunctured ⟨z.1, hCclosed.frontier_subset z.2⟩ =
        ⟨straight (b z.1), fun heq => by
          have hbp : b z.1 = p := straight.injective heq
          apply hpavoid
          exact ⟨z.1, hCclosed.frontier_subset z.2, by rw [hFeq z.2, hbp]⟩⟩ := by
      apply Subtype.ext
      exact congrArg straight (hFeq z.2)
    have hbDz : bD z =
        ⟨straight (b z.1), by
          rw [← hboundary, ← hbimage]
          exact ⟨b z.1, ⟨z.1, z.2, rfl⟩, rfl⟩⟩ := rfl
    have hRz : R (toPunctured ⟨z.1, hCclosed.frontier_subset z.2⟩) = bD z := by
      rw [hto, hbDz]
      apply Subtype.ext
      exact congrArg Subtype.val (hRfix (bD z))
    change bHomeo.symm
      (R (toPunctured ⟨z.1, hCclosed.frontier_subset z.2⟩)) = z
    rw [hRz]
    exact bHomeo.symm_apply_apply z
  exact False.elim (IsTriangle.no_retraction hC ⟨r, hrcont, hrfix⟩)

/-- A uniformly small perturbation of a triangle boundary has a uniformly small continuous
extension over the triangle.  This is the bounded, finite-dimensional Tietze extension theorem
applied to the displacement `b - h`. -/
theorem exists_continuous_extension_of_close_on_frontier
    {C : Set Plane} {b h : Plane → Plane} {r : ℝ}
    (hCclosed : IsClosed C) (hr : 0 < r)
    (hbcont : ContinuousOn b (frontier C)) (hhcont : ContinuousOn h C)
    (hclose : ∀ x ∈ frontier C, dist (b x) (h x) < r) :
    ∃ F : Plane → Plane,
      ContinuousOn F C ∧ Set.EqOn F b (frontier C) ∧
        ∀ x ∈ C, dist (F x) (h x) ≤ r := by
  let d : C(frontier C, Plane) :=
    ⟨fun x => b x.1 - h x.1,
      (continuousOn_iff_continuous_domRestrict.mp hbcont).sub
        (continuousOn_iff_continuous_domRestrict.mp
          (hhcont.mono hCclosed.frontier_subset))⟩
  let : TietzeExtension (Metric.closedBall (0 : Plane) r) :=
    Metric.instTietzeExtensionClosedBall ℝ 0 hr
  have hdBall : ∀ x, d x ∈ Metric.closedBall (0 : Plane) r := by
    intro x
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖b x.1 - h x.1‖ ≤ r
    rw [← dist_eq_norm]
    exact (hclose x.1 x.2).le
  obtain ⟨e, heBall, heq⟩ :=
    d.exists_forall_mem_restrict_eq isClosed_frontier hdBall
  let F : Plane → Plane := fun x => h x + e x
  refine ⟨F, hhcont.add e.continuous.continuousOn, ?_, ?_⟩
  · intro x hx
    have hex : e x = d ⟨x, hx⟩ := by
      exact congrArg (fun q : C(frontier C, Plane) => q ⟨x, hx⟩) heq
    change h x + e x = b x
    rw [hex]
    change h x + (b x - h x) = b x
    module
  · intro x hx
    change dist (h x + e x) (h x) ≤ r
    rw [dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_closedBall, dist_zero_left] using heBall x

/-- PL maps compose on a polygon when the first map embeds it onto another polygon.

The proof refines the source polygon at the breakpoints of the first PL presentation and at the
preimages of the breakpoints of the second.  On the resulting cyclic edge complex both maps are
affine edge by edge. -/
theorem IsPLOnSet.comp_polygonal_embedding (J J' : PolygonalCircle)
    {f g : Plane → Plane} (hf : IsPLOnSet J.carrier f)
    (hinj : Set.InjOn f J.carrier) (himage : f '' J.carrier = J'.carrier)
    (hg : IsPLOnSet J'.carrier g) :
    IsPLOnSet J.carrier (g ∘ f) := by
  classical
  obtain ⟨K, hKsupport, L, hLK, hLaffine⟩ := hf
  let A : PlaneComplex := PlaneComplex.active L
  have hAsupport : A.support = J.carrier := by
    change (PlaneComplex.active L).support = J.carrier
    rw [L.active_support, hLK.1, hKsupport]
  have hAgraph : ∀ s ∈ A.simplexes, s.card ≤ 2 := by
    intro s hs
    apply A.card_le_two_of_support_eq_frontier J.isCompact_closedRegion.isClosed
      (hAsupport.trans J.frontier_closedRegion.symm) hs
  have hAvertex : ∀ v : A.Vertex, A.position v ∈ A.support := by
    intro v
    change L.position v.1 ∈ (PlaneComplex.active L).support
    rw [L.active_support]
    exact v.2
  have hAaffine : ∀ s ∈ A.simplexes, IsAffineOn f (A.cellCarrier s) := by
    intro s hs
    exact (L.active_cellCarrier s).symm ▸
      hLaffine (s.map L.activeEmbedding) (L.mem_activeSimplexes.mp hs)
  obtain ⟨K', hK'support, L', hL'K', hL'affine⟩ := hg
  let B : PlaneComplex := PlaneComplex.active L'
  have hBsupport : B.support = J'.carrier := by
    change (PlaneComplex.active L').support = J'.carrier
    rw [L'.active_support, hL'K'.1, hK'support]
  have hBgraph : ∀ s ∈ B.simplexes, s.card ≤ 2 := by
    intro s hs
    apply B.card_le_two_of_support_eq_frontier J'.isCompact_closedRegion.isClosed
      (hBsupport.trans J'.frontier_closedRegion.symm) hs
  have hBvertex : ∀ v : B.Vertex, B.position v ∈ B.support := by
    intro v
    change L'.position v.1 ∈ (PlaneComplex.active L').support
    rw [L'.active_support]
    exact v.2
  have hBaffine : ∀ s ∈ B.simplexes, IsAffineOn g (B.cellCarrier s) := by
    intro s hs
    exact (L'.active_cellCarrier s).symm ▸
      hL'affine (s.map L'.activeEmbedding) (L'.mem_activeSimplexes.mp hs)
  have hBpreimage (v : B.Vertex) : ∃ x ∈ J.carrier, f x = B.position v := by
    have hv : B.position v ∈ J'.carrier := hBsupport ▸ hBvertex v
    rw [← himage] at hv
    obtain ⟨x, hx, hfx⟩ := hv
    exact ⟨x, hx, hfx⟩
  let preimage : B.Vertex → Plane := fun v => (hBpreimage v).choose
  have hpreimage_mem (v : B.Vertex) : preimage v ∈ J.carrier :=
    (hBpreimage v).choose_spec.1
  have hpreimage_eq (v : B.Vertex) : f (preimage v) = B.position v :=
    (hBpreimage v).choose_spec.2
  let breakpoints : Finset Plane :=
    (Finset.univ.image A.position) ∪ (Finset.univ.image preimage)
  have hbreakpoints : ∀ p ∈ breakpoints, p ∈ J.carrier := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
      rw [← hAsupport]
      exact hAvertex v
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
      exact hpreimage_mem v
  obtain ⟨R, hRcarrier, hRvertices⟩ :=
    J.exists_refinement_vertices breakpoints hbreakpoints
  have hARsupport : A.support = R.carrier := hAsupport.trans hRcarrier.symm
  have hARvertices : ∀ v : A.Vertex, R.IsVertexPoint (A.position v) := by
    intro v
    apply hRvertices
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  have hfEdge : ∀ i : ZMod R.n, IsAffineOn f (R.edgeSegment i) := by
    intro i
    obtain ⟨s, hs, his⟩ :=
      A.exists_face_containing_polygon_edge R hAgraph hARsupport
        (fun v _ => hARvertices v) i
    exact (hAaffine s hs).mono his
  have hedge : ∀ i : ZMod R.n,
      f '' R.edgeSegment i =
        segment ℝ (f (R.vertex i)) (f (R.vertex (i + 1))) := by
    intro i
    exact (hfEdge i).image_segment Set.Subset.rfl
  have hinjR : Set.InjOn f R.carrier := by
    rw [hRcarrier]
    exact hinj
  let R' : PolygonalCircle := R.mapEmbedding f hinjR hedge
  have hR'carrier : R'.carrier = J'.carrier := by
    calc
      R'.carrier = f '' R.carrier := R.mapEmbedding_carrier f hinjR hedge
      _ = f '' J.carrier := by rw [hRcarrier]
      _ = J'.carrier := himage
  have hBRsupport : B.support = R'.carrier := hBsupport.trans hR'carrier.symm
  have hBRvertices : ∀ v : B.Vertex, R'.IsVertexPoint (B.position v) := by
    intro v
    have hp : preimage v ∈ breakpoints :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    obtain ⟨i, hi⟩ := hRvertices (preimage v) hp
    refine ⟨i, ?_⟩
    rw [R.mapEmbedding_vertex f hinjR hedge, hi, hpreimage_eq]
  have hgEdge : ∀ i : ZMod R'.n, IsAffineOn g (R'.edgeSegment i) := by
    intro i
    obtain ⟨s, hs, his⟩ :=
      B.exists_face_containing_polygon_edge R' hBgraph hBRsupport
        (fun v _ => hBRvertices v) i
    exact (hBaffine s hs).mono his
  have hcompEdge : ∀ i : ZMod R.n, IsAffineOn (g ∘ f) (R.edgeSegment i) := by
    intro i
    apply (hgEdge i).comp (hfEdge i)
    intro x hx
    change f x ∈ (R.mapEmbedding f hinjR hedge).edgeSegment i
    rw [R.mapEmbedding_edgeSegment f hinjR hedge i]
    exact ⟨x, hx, rfl⟩
  refine ⟨R.edgeComplex, R.edgeComplex_support.trans hRcarrier,
    R.edgeComplex, PlaneComplex.Subdivides.refl R.edgeComplex, ?_⟩
  intro s hs
  obtain ⟨-, i, hsi⟩ := R.mem_edgeFaces_iff.mp hs
  apply (hcompEdge i).mono
  have hpair : R.edgeComplex.cellCarrier
      ({i, i + 1} : Finset (ZMod R.n)) = R.edgeSegment i := by
    change convexHull ℝ (R.vertex '' (({i, i + 1} : Finset (ZMod R.n)) :
      Set (ZMod R.n))) = segment ℝ (R.vertex i) (R.vertex (i + 1))
    rw [← convexHull_pair]
    congr 1
    ext x
    simp
  rw [← hpair]
  exact convexHull_mono (Set.image_mono hsi)

namespace PlaneComplex

open LeanEval.Topology.ClassificationOfSurfaces.Moise.PlaneComplex

/-- A finite plane complex is a combinatorial 2-manifold-with-boundary in the weak sense needed
by the approximation theorem: purely two-dimensional, with every edge in at most two cells.
(Moise additionally asks for connected vertex links; embeddability in the plane forces the link
conditions, so they are omitted from the hypothesis here — if the proof turns out to need them,
strengthen this predicate rather than weakening the theorem.) -/
def IsCombinatorial2ManifoldWithBoundary (K : PlaneComplex) : Prop :=
  K.IsPure2 ∧ ∀ e ∈ K.edges, (K.cells.filter fun s => e ⊆ s).card ≤ 2

/-- An injective map preserves the exact face-to-face intersection of two simplex carriers. -/
theorem image_cellCarrier_inter {K : PlaneComplex} {h : Plane → Plane}
    (hinj : Set.InjOn h K.support) {s t : Finset K.Vertex}
    (hs : s ∈ K.simplexes) (ht : t ∈ K.simplexes) :
    h '' K.cellCarrier s ∩ h '' K.cellCarrier t =
      h '' K.cellCarrier (s ∩ t) := by
  apply Set.Subset.antisymm
  · rintro y ⟨⟨x, hxs, rfl⟩, z, hzt, hzx⟩
    have hxSupport := K.cellCarrier_subset_support hs hxs
    have hzSupport := K.cellCarrier_subset_support ht hzt
    have hzx' : z = x := hinj hzSupport hxSupport hzx
    subst z
    refine ⟨x, ?_, rfl⟩
    have hinter : K.cellCarrier s ∩ K.cellCarrier t = K.cellCarrier (s ∩ t) := by
      simpa only [PlaneComplex.cellCarrier] using K.face_inter s hs t ht
    rw [← hinter]
    exact ⟨hxs, hzt⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hy
    subst y
    have hsubS : K.cellCarrier (s ∩ t) ⊆ K.cellCarrier s :=
      convexHull_mono (Set.image_mono Finset.inter_subset_left)
    have hsubT : K.cellCarrier (s ∩ t) ⊆ K.cellCarrier t :=
      convexHull_mono (Set.image_mono Finset.inter_subset_right)
    exact ⟨⟨x, hsubS hx, rfl⟩, x, hsubT hx, rfl⟩

/-- Images of disjoint faces of an embedded finite graph have disjoint metric thickenings. -/
theorem exists_disjoint_thickenings_image_cellCarriers {K : PlaneComplex}
    {h : Plane → Plane} (hcont : ContinuousOn h K.support)
    (hinj : Set.InjOn h K.support) {s t : Finset K.Vertex}
    (hs : s ∈ K.simplexes) (ht : t ∈ K.simplexes) (hst : Disjoint s t) :
    ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.thickening δ (h '' K.cellCarrier s))
        (Metric.thickening δ (h '' K.cellCarrier t)) := by
  have hcompactS : IsCompact (h '' K.cellCarrier s) :=
    (K.isCompact_cellCarrier s).image_of_continuousOn
      (hcont.mono (K.cellCarrier_subset_support hs))
  have hcompactT : IsCompact (h '' K.cellCarrier t) :=
    (K.isCompact_cellCarrier t).image_of_continuousOn
      (hcont.mono (K.cellCarrier_subset_support ht))
  have hdisjoint : Disjoint (h '' K.cellCarrier s) (h '' K.cellCarrier t) := by
    rw [Set.disjoint_iff_inter_eq_empty, K.image_cellCarrier_inter hinj hs ht]
    have hinter : s ∩ t = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hst
    rw [hinter, PlaneComplex.cellCarrier]
    simp
  exact hdisjoint.exists_thickenings hcompactS hcompactT.isClosed

/-- A finite embedded two-complex has one positive separation radius which works for every
maximal cell and every complex vertex not belonging to that cell. -/
theorem exists_uniform_vertex_cell_separation (K : PlaneComplex)
    {h : Plane → Plane} (hcont : ContinuousOn h K.support)
    (hinj : Set.InjOn h K.support) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (t : {t : Finset K.Vertex // t ∈ K.cells}) (v : K.Vertex),
        ({v} : Finset K.Vertex) ∈ K.simplexes → v ∉ t.1 →
          Disjoint (Metric.closedBall (h (K.position v)) r)
            (Metric.cthickening r (h '' K.cellCarrier t.1)) := by
  classical
  let I := Option ({t : Finset K.Vertex // t ∈ K.cells} × K.Vertex)
  let P : I → ℝ → Prop
    | none, _ => True
    | some (t, v), r =>
        v ∈ t.1 ∨ ({v} : Finset K.Vertex) ∉ K.simplexes ∨
          Disjoint (Metric.closedBall (h (K.position v)) r)
            (Metric.cthickening r (h '' K.cellCarrier t.1))
  have hlocal : ∀ i : I, ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε → P i r := by
    intro i
    rcases i with _ | ⟨t, v⟩
    · exact ⟨1, by norm_num, fun _ _ _ => trivial⟩
    · by_cases hvt : v ∈ t.1
      · exact ⟨1, by norm_num, fun _ _ _ => Or.inl hvt⟩
      · by_cases hv : ({v} : Finset K.Vertex) ∈ K.simplexes
        swap
        · exact ⟨1, by norm_num, fun _ _ _ => Or.inr (Or.inl hv)⟩
        obtain ⟨ε, hε, hdis⟩ := K.exists_disjoint_thickenings_image_cellCarriers
          hcont hinj hv (K.mem_simplexes_of_mem_cells t.2)
          (Finset.disjoint_singleton_left.mpr hvt)
        refine ⟨ε, hε, fun r hr hrε => Or.inr (Or.inr ?_)⟩
        have hvCenter : h (K.position v) ∈ h '' K.cellCarrier {v} := by
          refine ⟨K.position v, subset_convexHull ℝ _ ?_, rfl⟩
          exact ⟨v, Finset.mem_singleton_self v, rfl⟩
        exact hdis.mono
          ((Metric.closedBall_subset_cthickening hvCenter r).trans
            (Metric.cthickening_subset_thickening' hε hrε _))
          (Metric.cthickening_subset_thickening' hε hrε _)
  obtain ⟨ε, hε, huniform⟩ := exists_pos_uniform_fintype' P hlocal
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  refine ⟨r, hr, ?_⟩
  intro t v hv hvt
  have hP := huniform (some (t, v)) r hr (half_lt_self hε)
  rcases hP with hmem | hnotface | hdis
  · exact (hvt hmem).elim
  · exact (hnotface hv).elim
  · exact hdis

end PlaneComplex

namespace PlaneComplex

open LeanEval.Topology.ClassificationOfSurfaces.Moise.PlaneComplex

/-- A repositioning map is injective on the support of its source complex. -/
private theorem repositionMap_injOn_support (P : PlaneComplex)
    (qpos : P.Vertex → Plane) (qinj : Function.Injective qpos)
    (qaff : ∀ s ∈ P.simplexes, AffineIndependent ℝ fun v : s => qpos v)
    (qface : ∀ s ∈ P.simplexes, ∀ t ∈ P.simplexes,
      convexHull ℝ (qpos '' (s : Set P.Vertex)) ∩
          convexHull ℝ (qpos '' (t : Set P.Vertex)) =
        convexHull ℝ (qpos '' ((s ∩ t : Finset P.Vertex) : Set P.Vertex))) :
    Set.InjOn (P.repositionMap qpos qinj qaff qface) P.support := by
  intro x hx y hy hxy
  have hxF : P.repositionMap qpos qinj qaff qface x =
      (P.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx⟩).1 := by
    simp [PlaneComplex.repositionMap, hx]
  have hyF : P.repositionMap qpos qinj qaff qface y =
      (P.repositionHomeomorphAll qpos qinj qaff qface ⟨y, hy⟩).1 := by
    simp [PlaneComplex.repositionMap, hy]
  have heq : P.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx⟩ =
      P.repositionHomeomorphAll qpos qinj qaff qface ⟨y, hy⟩ := by
    apply Subtype.ext
    simpa [← hxF, ← hyF] using hxy
  exact congrArg Subtype.val
    ((P.repositionHomeomorphAll qpos qinj qaff qface).injective heq)

/-- A repositioning map carries the source support onto the repositioned support. -/
private theorem repositionMap_image_support (P : PlaneComplex)
    (qpos : P.Vertex → Plane) (qinj : Function.Injective qpos)
    (qaff : ∀ s ∈ P.simplexes, AffineIndependent ℝ fun v : s => qpos v)
    (qface : ∀ s ∈ P.simplexes, ∀ t ∈ P.simplexes,
      convexHull ℝ (qpos '' (s : Set P.Vertex)) ∩
          convexHull ℝ (qpos '' (t : Set P.Vertex)) =
        convexHull ℝ (qpos '' ((s ∩ t : Finset P.Vertex) : Set P.Vertex))) :
    P.repositionMap qpos qinj qaff qface '' P.support =
      (P.reposition qpos qinj qaff qface).support := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ P.support := hx
    have hFx : P.repositionMap qpos qinj qaff qface x =
        (P.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx'⟩).1 := by
      simp [PlaneComplex.repositionMap, hx']
    rw [hFx]
    exact (P.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx'⟩).2
  · intro hy
    obtain ⟨x, hx⟩ :=
      (P.repositionHomeomorphAll qpos qinj qaff qface).surjective ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    rw [show P.repositionMap qpos qinj qaff qface x.1 =
      (P.repositionHomeomorphAll qpos qinj qaff qface x).1 by
        simp [PlaneComplex.repositionMap, x.2]]
    exact congrArg Subtype.val hx

/-- Every face of a graph complex supporting a triangular frontier lies in an edge face. -/
private theorem exists_edge_face_of_support_eq_triangle (A : PlaneComplex)
    {C : Set Plane} (hC : IsTriangle C) (hAsupport : A.support = frontier C)
    (hAgraph : ∀ s ∈ A.simplexes, s.card ≤ 2)
    (hAvertex : ∀ v, A.position v ∈ A.support) :
    ∀ s ∈ A.simplexes, ∃ t ∈ A.simplexes, s ⊆ t ∧ t.card = 2 := by
  obtain ⟨J, hJcarrier⟩ := IsTriangle.exists_polygonalCircle hC
  have hAJsupport : A.support = J.carrier := hAsupport.trans hJcarrier.symm
  obtain ⟨R, hRcarrier, hRvertices⟩ :=
    J.exists_refinement_containing_complex_vertices A hAJsupport hAvertex
  have hARsupport : A.support = R.carrier := hAJsupport.trans hRcarrier.symm
  intro s hs
  have hspos : 0 < s.card := Finset.card_pos.mpr (A.nonempty_of_mem s hs)
  have hsle := hAgraph s hs
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with hsone | hstwo
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsone
    obtain ⟨i, hi⟩ := hRvertices v
    obtain ⟨t, ht, hit⟩ := A.exists_face_containing_polygon_edge R hAgraph
      hARsupport (fun w _ => hRvertices w) i
    have hvIn : v ∈ t := by
      have hpBoth : A.position v ∈
          A.cellCarrier ({v} : Finset A.Vertex) ∩ A.cellCarrier t := by
        refine ⟨by simp [PlaneComplex.cellCarrier], hit ?_⟩
        rw [← hi]
        exact left_mem_segment ℝ _ _
      by_contra hvnot
      have hinter := A.face_inter ({v} : Finset A.Vertex) hs t ht
      have hempty : ({v} : Finset A.Vertex) ∩ t = ∅ := by simp [hvnot]
      rw [hempty] at hinter
      change A.position v ∈
        convexHull ℝ (A.position '' (({v} : Finset A.Vertex) : Set A.Vertex)) ∩
          convexHull ℝ (A.position '' (t : Set A.Vertex)) at hpBoth
      rw [hinter] at hpBoth
      simp at hpBoth
    have htcard : t.card = 2 := by
      have htpos : 0 < t.card := Finset.card_pos.mpr (A.nonempty_of_mem t ht)
      have htle := hAgraph t ht
      rcases (show t.card = 1 ∨ t.card = 2 by omega) with htone | httwo
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp htone
        have hleft : R.vertex i = A.position w := by
          simpa [PlaneComplex.cellCarrier] using
            hit (left_mem_segment ℝ (R.vertex i) (R.vertex (i + 1)))
        have hright : R.vertex (i + 1) = A.position w := by
          simpa [PlaneComplex.cellCarrier] using
            hit (right_mem_segment ℝ (R.vertex i) (R.vertex (i + 1)))
        exact (R.adjacent_ne i (hleft.trans hright.symm)).elim
      · exact httwo
    exact ⟨t, ht, by simpa using hvIn, htcard⟩
  · exact ⟨s, hs, Finset.Subset.rfl, hstwo⟩

end PlaneComplex

/-- A polygonal arc extracted from a broken line is the PL image of a straight segment. -/
theorem brokenLine_has_PL_segment_model {U : Set Plane} (B : BrokenLineData U) :
    ∃ (S : PlaneComplex) (F : Plane → Plane),
      S.support = segment ℝ (planePoint 0 0) (planePoint B.resolvedWalk.length 0) ∧
      IsPLOn S F ∧ Set.InjOn F S.support ∧ F '' S.support = B.resolvedCarrier ∧
      F (planePoint 0 0) = B.start ∧
      F (planePoint B.resolvedWalk.length 0) = B.finish := by
  let A : PlaneComplex := PlaneComplex.active B.resolvedComplex
  have hAvertex : ∀ v, A.position v ∈ A.support := by
    intro v
    change B.resolvedComplex.position v.1 ∈ A.support
    rw [B.resolvedComplex.active_support]
    exact v.2
  have hAgraph : ∀ s ∈ A.simplexes, s.card ≤ 2 := by
    intro s hs
    have hsResolved := B.resolvedComplex.mem_activeSimplexes.mp hs
    calc
      s.card = (s.map B.resolvedComplex.activeEmbedding).card :=
        (Finset.card_map B.resolvedComplex.activeEmbedding).symm
      _ ≤ 2 := B.resolvedComplex_card_le_two hsResolved
  have hAaffine : ∀ s ∈ A.simplexes,
      IsAffineOn B.resolvedStraighten (A.cellCarrier s) := by
    intro s hs
    exact (B.resolvedComplex.active_cellCarrier s).symm ▸
      B.resolvedStraighten_affineOn_faces _
        (B.resolvedComplex.mem_activeSimplexes.mp hs)
  have hAinj : Set.InjOn B.resolvedStraighten A.support := by
    rw [B.resolvedComplex.active_support, B.resolvedComplex_support]
    exact B.resolvedStraighten_injectiveOn
  let S : PlaneComplex :=
    A.mapGraph B.resolvedStraighten hAvertex hAinj hAgraph hAaffine
  have hSsupport : S.support =
      segment ℝ (planePoint 0 0) (planePoint B.resolvedWalk.length 0) := by
    change (A.mapGraph B.resolvedStraighten hAvertex hAinj hAgraph hAaffine).support = _
    rw [A.mapGraph_support B.resolvedStraighten hAvertex hAinj hAgraph hAaffine,
      B.resolvedComplex.active_support, B.resolvedComplex_support,
      B.resolvedStraighten_image]
  let qpos : S.Vertex → Plane := A.position
  have qinj : Function.Injective qpos := A.position_injective
  have qaff : ∀ s ∈ S.simplexes, AffineIndependent ℝ fun v : s => qpos v := by
    intro s hs
    exact A.affineIndependent s hs
  have qface : ∀ s ∈ S.simplexes, ∀ t ∈ S.simplexes,
      convexHull ℝ (qpos '' (s : Set S.Vertex)) ∩
          convexHull ℝ (qpos '' (t : Set S.Vertex)) =
        convexHull ℝ (qpos '' ((s ∩ t : Finset S.Vertex) : Set S.Vertex)) := by
    intro s hs t ht
    exact A.face_inter s hs t ht
  let F : Plane → Plane := S.repositionMap qpos qinj qaff qface
  have hRsupport : (S.reposition qpos qinj qaff qface).support = A.support := by
    rfl
  let v0R : B.resolvedComplex.ActiveVertex :=
    ⟨B.resolvedWalk.getVert 0, B.resolvedVertex_mem_support 0⟩
  let vnR : B.resolvedComplex.ActiveVertex :=
    ⟨B.resolvedWalk.getVert B.resolvedWalk.length,
      B.resolvedVertex_mem_support (Fin.last B.resolvedWalk.length)⟩
  let v0A : A.Vertex := v0R
  let vnA : A.Vertex := vnR
  let v0 : S.Vertex := v0A
  let vn : S.Vertex := vnA
  have hv0 : ({v0} : Finset S.Vertex) ∈ S.simplexes := by
    change ({v0R} : Finset B.resolvedComplex.ActiveVertex) ∈
      B.resolvedComplex.activeSimplexes
    apply B.resolvedComplex.mem_activeSimplexes.mpr
    rw [Finset.map_singleton]
    change ({B.resolvedWalk.getVert 0} :
      Finset B.arrangementMesh.toPlaneComplex.Vertex) ∈ B.resolvedComplex.simplexes
    exact B.resolvedVertex_face 0
  have hvn : ({vn} : Finset S.Vertex) ∈ S.simplexes := by
    change ({vnR} : Finset B.resolvedComplex.ActiveVertex) ∈
      B.resolvedComplex.activeSimplexes
    apply B.resolvedComplex.mem_activeSimplexes.mpr
    rw [Finset.map_singleton]
    change ({B.resolvedWalk.getVert B.resolvedWalk.length} :
      Finset B.arrangementMesh.toPlaneComplex.Vertex) ∈ B.resolvedComplex.simplexes
    exact B.resolvedVertex_face (Fin.last B.resolvedWalk.length)
  have hSpos0 : S.position v0 = planePoint 0 0 := by
    exact B.resolvedStraighten_start
  have hSposn : S.position vn = planePoint B.resolvedWalk.length 0 := by
    exact B.resolvedStraighten_finish
  have hqpos0 : qpos v0 = B.start := by
    exact B.resolvedVertex_start
  have hqposn : qpos vn = B.finish := by
    exact B.resolvedVertex_finish
  refine ⟨S, F, hSsupport, S.repositionMap_isPL qpos qinj qaff qface, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxF : F x =
        (S.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx⟩).1 := by
      simp [F, PlaneComplex.repositionMap, hx]
    have hyF : F y =
        (S.repositionHomeomorphAll qpos qinj qaff qface ⟨y, hy⟩).1 := by
      simp [F, PlaneComplex.repositionMap, hy]
    have heq : S.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx⟩ =
        S.repositionHomeomorphAll qpos qinj qaff qface ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa [← hxF, ← hyF] using hxy
    exact congrArg Subtype.val
      ((S.repositionHomeomorphAll qpos qinj qaff qface).injective heq)
  · rw [← B.resolvedComplex_support, ← B.resolvedComplex.active_support,
      ← hRsupport]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ S.support := hx
      have hFx : F x =
          (S.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx'⟩).1 := by
        simp [F, PlaneComplex.repositionMap, hx']
      rw [hFx]
      exact (S.repositionHomeomorphAll qpos qinj qaff qface ⟨x, hx'⟩).2
    · intro hy
      obtain ⟨x, hx⟩ :=
        (S.repositionHomeomorphAll qpos qinj qaff qface).surjective ⟨y, hy⟩
      refine ⟨x.1, x.2, ?_⟩
      rw [show F x.1 =
        (S.repositionHomeomorphAll qpos qinj qaff qface x).1 by
          simp [F, PlaneComplex.repositionMap, x.2]]
      exact congrArg Subtype.val hx
  · calc
      F (planePoint 0 0) = F (S.position v0) := congrArg F hSpos0.symm
      _ = qpos v0 := S.repositionMap_position qpos qinj qaff qface v0 hv0
      _ = B.start := hqpos0
  · calc
      F (planePoint B.resolvedWalk.length 0) = F (S.position vn) :=
        congrArg F hSposn.symm
      _ = qpos vn := S.repositionMap_position qpos qinj qaff qface vn hvn
      _ = B.finish := hqposn

-- Adapted from LeanPool.ClassificationOfSurfaces, Moise/PolygonalSchoenflies.lean.
/-- Restrict a finite PL certificate on a polygonal disk to its polygonal frontier. -/
theorem FinitePLHomeomorphOn.isPLOnSet_polygonal_frontier
    {h : Plane ≃ₜ Plane} {A : Set Plane} (F : FinitePLHomeomorphOn h A)
    (J : PolygonalCircle) (hA : A = J.closedRegion) :
    IsPLOnSet J.carrier h := by
  let M : Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise.TriangleMesh := F.complex.toTriangleMesh
  let B := M.boundaryComplex
  have hMdisk : M.toPlaneComplex.support = J.closedRegion := by
    exact (F.complex.toTriangleMesh_support F.pure).trans (F.support_eq.trans hA)
  have hBsupport : B.support = J.carrier := by
    calc
      B.support = M.boundaryCarrier := M.boundaryComplex_support
      _ = frontier M.toPlaneComplex.support :=
        M.boundaryCarrier_eq_frontier_of_polygonalDisk J hMdisk
      _ = J.carrier := by rw [hMdisk, J.frontier_closedRegion]
  refine ⟨B, hBsupport, B, PlaneComplex.Subdivides.refl B, ?_⟩
  intro s hs
  have hsM : s ∈ M.toPlaneComplex.simplexes :=
    M.boundaryComplex_simplex_mem_toPlaneComplex hs
  obtain ⟨hsne, t, ht, hst⟩ := M.mem_faces_iff.mp hsM
  have hsF : s ∈ F.complex.simplexes := by
    apply F.complex.down_closed t (F.complex.mem_simplexes_of_mem_cells ht) s hst hsne
  exact F.affineOn s hsF

/-- **Theorem boundary** (Moise Ch. 5, Thms. 3-6: combinatorial Schoenflies / cone extension).

A map that is PL and injective on the frontier of a triangle, carrying it onto the frontier of a
second triangle, extends to a map of the closed triangles with the same properties.  Moise proves
this by coning from an interior point: the extension is linear on each segment from the cone
point to the boundary. -/
theorem pl_extension_of_triangle_boundary {C C' : Set Plane}
    (hC : IsTriangle C) (hC' : IsTriangle C') {f : Plane → Plane}
    (hpl : IsPLOnSet (frontier C) f) (hinj : Set.InjOn f (frontier C))
    (himage : f '' frontier C = frontier C') :
    ∃ F : Plane → Plane,
      Set.EqOn F f (frontier C) ∧ ContinuousOn F C ∧ Set.InjOn F C ∧
      F '' C = C' ∧ IsPLOnSet C F ∧
        Nonempty (FinitePLHomeomorphBetween F C C') := by
  obtain ⟨K, hKsupport, hplK⟩ := hpl
  obtain ⟨L, hLK, hLaffine⟩ := hplK
  let A : PlaneComplex := PlaneComplex.active L
  have hAsupport : A.support = frontier C := by
    change (PlaneComplex.active L).support = frontier C
    rw [L.active_support, hLK.1, hKsupport]
  have hAgraph : ∀ s ∈ A.simplexes, s.card ≤ 2 := by
    intro s hs
    exact A.card_le_two_of_support_eq_frontier hC.isCompact.isClosed hAsupport hs
  have hAvertex : ∀ v, A.position v ∈ A.support := by
    intro v
    change L.position v.1 ∈ (PlaneComplex.active L).support
    rw [L.active_support]
    exact v.2
  have hAaffine : ∀ s ∈ A.simplexes, IsAffineOn f (A.cellCarrier s) := by
    intro s hs
    exact (L.active_cellCarrier s).symm ▸
      hLaffine (s.map L.activeEmbedding) (L.mem_activeSimplexes.mp hs)
  have hApure1 :=
    A.exists_edge_face_of_support_eq_triangle hC hAsupport hAgraph hAvertex
  have hinjA : Set.InjOn f A.support := by
    rw [hAsupport]
    exact hinj
  let B : PlaneComplex := A.mapGraph f hAvertex hinjA hAgraph hAaffine
  have hBsupport : B.support = frontier C' := by
    change (A.mapGraph f hAvertex hinjA hAgraph hAaffine).support = frontier C'
    rw [A.mapGraph_support f hAvertex hinjA hAgraph hAaffine,
      hAsupport, himage]
  obtain ⟨c, hc, hcavoid⟩ := hC.exists_interior_not_mem_range A.position
  obtain ⟨c', hc', hc'avoid⟩ := hC'.exists_interior_not_mem_range B.position
  let P : PlaneComplex :=
    A.cone C hC.convex c hc hcavoid hAgraph hAsupport
  let Q : PlaneComplex :=
    B.cone C' hC'.convex c' hc' hc'avoid
      (fun s hs => by exact hAgraph s hs) hBsupport
  have hPsupport : P.support = C := by
    exact A.cone_support_eq C hC.convex hC.isCompact c hc hcavoid hAgraph hAsupport
      hC.frontier_nonempty
  have hPpure : P.IsPure2 := by
    intro u hu
    change u ∈ A.coneSimplexes at hu
    obtain ⟨huNonempty, s, hs, hus⟩ := A.mem_coneSimplexes_iff.mp hu
    obtain ⟨e, he, hse, hecard⟩ := hApure1 s hs
    let T : Finset P.Vertex := insert none (A.liftFace e)
    refine ⟨T, ?_, ?_, ?_⟩
    · change T ∈ A.coneSimplexes
      exact A.mem_coneSimplexes_iff.mpr
        ⟨⟨none, Finset.mem_insert_self none _⟩, e, he, Finset.Subset.rfl⟩
    · apply hus.trans
      exact Finset.insert_subset_insert none (Finset.map_subset_map.mpr hse)
    · calc
        T.card = (A.liftFace e).card + 1 := by
          apply Finset.card_insert_of_notMem
          intro hn
          obtain ⟨v, hv, hnone⟩ := Finset.mem_map.mp hn
          exact Option.some_ne_none v hnone
        _ = e.card + 1 := by simp [PlaneComplex.liftFace]
        _ = 3 := by omega
  have hQsupport : Q.support = C' := by
    exact B.cone_support_eq C' hC'.convex hC'.isCompact c' hc' hc'avoid
      (fun s hs => by exact hAgraph s hs) hBsupport hC'.frontier_nonempty
  have hsimplexes : P.simplexes = Q.simplexes := by rfl
  let qpos : P.Vertex → Plane := Q.position
  have qinj : Function.Injective qpos := Q.position_injective
  have qaff : ∀ s ∈ P.simplexes, AffineIndependent ℝ fun v : s => qpos v := by
    intro s hs
    exact Q.affineIndependent s (hsimplexes ▸ hs)
  have qface : ∀ s ∈ P.simplexes, ∀ t ∈ P.simplexes,
      convexHull ℝ (qpos '' (s : Set P.Vertex)) ∩
          convexHull ℝ (qpos '' (t : Set P.Vertex)) =
        convexHull ℝ (qpos '' ((s ∩ t : Finset P.Vertex) : Set P.Vertex)) := by
    intro s hs t ht
    exact Q.face_inter s (hsimplexes ▸ hs) t (hsimplexes ▸ ht)
  let F : Plane → Plane := P.repositionMap qpos qinj qaff qface
  have hRsupport : (P.reposition qpos qinj qaff qface).support = C' := by
    change Q.support = C'
    exact hQsupport
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxA : x ∈ A.support := by
      rw [hAsupport]
      exact hx
    rw [PlaneComplex.support] at hxA
    simp only [Set.mem_iUnion] at hxA
    obtain ⟨s, hs, hxs⟩ := hxA
    obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := A.exists_weights_of_mem_cellCarrier hxs
    let w : P.Vertex → ℝ := A.coneWeights z
    let t : Finset P.Vertex := A.liftFace s
    have ht : t ∈ P.simplexes := by
      change t ∈ A.coneSimplexes
      apply A.mem_coneSimplexes_iff.mpr
      refine ⟨?_, s, hs, Finset.subset_insert none (A.liftFace s)⟩
      obtain ⟨v, hv⟩ := A.nonempty_of_mem s hs
      exact ⟨some v, by simp [t, PlaneComplex.liftFace, hv]⟩
    have hwsupp : ∀ v ∉ t, w v = 0 := by
      intro v hv
      cases v with
      | none => rfl
      | some v =>
          exact hzsupp v (by
            intro hvs
            apply hv
            exact Finset.mem_map.mpr ⟨v, hvs, rfl⟩)
    have hw0 : ∀ v, 0 ≤ w v := by
      intro v
      cases v with
      | none => exact le_rfl
      | some v => exact hz0 v
    have hw1 : ∑ v, w v = 1 := by
      change ∑ v, A.coneWeights z v = 1
      rw [A.sum_coneWeights]
      exact hz1
    let xr : GeometricRealization P.Vertex P.simplexes :=
      ⟨w, ⟨hw0, hw1⟩, t, ht, hwsupp⟩
    have hPbary : P.baryEval w = x := by
      change (A.cone C hC.convex c hc hcavoid hAgraph hAsupport).baryEval
        (A.coneWeights z) = x
      rw [A.cone_baryEval_coneWeights]
      exact hzeval
    have hF : F x = (P.reposition qpos qinj qaff qface).baryEval w := by
      rw [← hPbary]
      exact P.repositionMap_apply_realization qpos qinj qaff qface xr
    have htarget : (P.reposition qpos qinj qaff qface).baryEval w =
        (A.mapGraph f hAvertex hinjA hAgraph hAaffine).baryEval z := by
      change (∑ o : Option A.Vertex, A.coneWeights z o • qpos o) =
        ∑ v : A.Vertex, z v • f (A.position v)
      rw [Fintype.sum_option]
      simp only [PlaneComplex.coneWeights_none, zero_smul, zero_add,
        PlaneComplex.coneWeights_some]
      apply Finset.sum_congr rfl
      intro v hv
      rfl
    have hboundary : (A.mapGraph f hAvertex hinjA hAgraph hAaffine).baryEval z = f x := by
      rw [A.mapGraph_baryEval_eq f hAvertex hinjA hAgraph hAaffine hs
        hzsupp hz0 hz1, hzeval]
    rw [hF, htarget, hboundary]
  · rw [← hPsupport]
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun z : P.support =>
        (P.repositionHomeomorphAll qpos qinj qaff qface z).1 :=
      continuous_subtype_val.comp
        (P.repositionHomeomorphAll qpos qinj qaff qface).continuous
    convert hcont using 1
    funext z
    simp [Set.domRestrict, F, PlaneComplex.repositionMap, z.2]
  · rw [← hPsupport]
    exact P.repositionMap_injOn_support qpos qinj qaff qface
  · rw [← hPsupport, ← hRsupport]
    exact P.repositionMap_image_support qpos qinj qaff qface
  · exact ⟨P, hPsupport, P.repositionMap_isPL qpos qinj qaff qface⟩
  · refine ⟨{
      complex := P
      support_eq := hPsupport
      pure := hPpure
      vertex_mem_support := ?_
      affineOn := ?_
      injOn := ?_
      image_eq := ?_ }⟩
    · intro v
      rw [hPsupport]
      cases v with
      | none =>
          change c ∈ C
          exact interior_subset hc
      | some v =>
          change A.position v ∈ C
          apply hC.isCompact.isClosed.frontier_subset
          rw [← hAsupport]
          exact hAvertex v
    · intro s hs
      exact P.repositionMap_affineOn_face qpos qinj qaff qface hs
    · rw [← hPsupport]
      exact P.repositionMap_injOn_support qpos qinj qaff qface
    · rw [← hPsupport, ← hRsupport]
      exact P.repositionMap_image_support qpos qinj qaff qface

/-- A PL embedding of a triangular boundary onto a polygon extends over the polygonal disk.

The target polygon is straightened by the finite PL Schoenflies homeomorphism, the triangular
boundary problem is solved by coning, and the result is pulled back through the inverse
straightening using common subdivision. -/
theorem pl_extension_of_triangle_to_polygon_boundary {C : Set Plane}
    (hC : IsTriangle C) (J : PolygonalCircle) {f : Plane → Plane}
    (hpl : IsPLOnSet (frontier C) f) (hinj : Set.InjOn f (frontier C))
    (himage : f '' frontier C = J.carrier) :
    ∃ F : Plane → Plane,
      Set.EqOn F f (frontier C) ∧ ContinuousOn F C ∧ Set.InjOn F C ∧
      F '' C = J.closedRegion ∧ IsPLOnSet C F ∧
        Nonempty (FinitePLHomeomorphBetween F C J.closedRegion) := by
  obtain ⟨straight, formulas, ⟨D, hD, hboundary, hregion⟩, hfix⟩ :=
    J.polygonal_schoenflies_rel Set.univ isOpen_univ (Set.subset_univ _)
  obtain ⟨straightPL⟩ := certificate_of_formulas straight formulas.forward J.closedRegionMesh
  have hstraightBoundary : IsPLOnSet J.carrier straight :=
    FinitePLHomeomorphOn.isPLOnSet_polygonal_frontier straightPL J J.closedRegionMesh_support
  obtain ⟨JC, hJC⟩ := IsTriangle.exists_polygonalCircle hC
  have hplJC : IsPLOnSet JC.carrier f := by simpa only [hJC] using hpl
  have himageJC : f '' JC.carrier = J.carrier := by simpa only [hJC] using himage
  have hcompPL : IsPLOnSet (frontier C) (straight ∘ f) := by
    have hcomp := IsPLOnSet.comp_polygonal_embedding JC J hplJC
      (by simpa only [hJC] using hinj) himageJC hstraightBoundary
    simpa only [hJC] using hcomp
  have hcompImage : (straight ∘ f) '' frontier C = frontier D := by
    rw [Set.image_comp, himage, hboundary]
  obtain ⟨E, hEboundary, hEcontinuous, hEinj, hEimage, hEpl, ⟨Ecert⟩⟩ :=
    pl_extension_of_triangle_boundary hC hD hcompPL
      (by
        intro x hx y hy hxy
        exact hinj hx hy (straight.injective hxy)) hcompImage
  let straightOnRegion : FinitePLHomeomorphOn straight J.closedRegion :=
    straightPL.congrSet J.closedRegionMesh_support
  let inverseOnD : FinitePLHomeomorphOn straight.symm D :=
    straightOnRegion.symm.congrSet hregion
  let H : Plane → Plane := straight.symm ∘ E
  let Hcert₀ : FinitePLHomeomorphBetween H C (straight.symm '' D) :=
    Ecert.transAmbient inverseOnD
  have hinverseRegion : straight.symm '' D = J.closedRegion := by
    rw [← hregion, Set.image_image]
    simp
  let Hcert : FinitePLHomeomorphBetween H C J.closedRegion :=
    Hcert₀.congrTarget hinverseRegion
  refine ⟨H, ?_, Hcert.continuousOn, Hcert.injOn, Hcert.image_eq,
    Hcert.isPLOnSet, ⟨Hcert⟩⟩
  intro x hx
  change straight.symm (E x) = f x
  rw [hEboundary hx]
  exact straight.symm_apply_apply (f x)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
