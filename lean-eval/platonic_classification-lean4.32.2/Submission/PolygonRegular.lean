import Submission.PolygonAdjacency
import Submission.Helpers

namespace Submission.PolygonRegular

open LeanEval.Geometry.PlatonicClassification
open Submission.Helpers
open Submission.PolygonModels
open Submission.PolygonFaces
open Submission.PolygonSymmetries
open Submission.PolygonAdjacency
open Submission.PolytopeFaces

open scoped Topology

private theorem exists_flagVertexIndex {k : ℕ}
    (F : (polygon k).Flag) :
    ∃ i : ZMod (4 * (k + 1)),
      cyclicVertex k i ∈ F.face 0 := by
  rcases flagFaceVertices_nonempty F 0 with ⟨x, hx⟩
  have hxData :=
    (mem_faceVertices (polygon k) (F.face 0) x).mp hx
  rcases polygonVertex_eq_cyclicVertex hxData.1 with ⟨i, rfl⟩
  exact ⟨i, hxData.2⟩

/-- The cyclic index of the unique vertex in the rank-zero flag face. -/
noncomputable def flagVertexIndex {k : ℕ}
    (F : (polygon k).Flag) :
    ZMod (4 * (k + 1)) :=
  Classical.choose (exists_flagVertexIndex F)

theorem flagVertex_mem_faceZero {k : ℕ}
    (F : (polygon k).Flag) :
    cyclicVertex k (flagVertexIndex F) ∈ F.face 0 :=
  Classical.choose_spec (exists_flagVertexIndex F)

theorem flagVertex_mem_faceOne {k : ℕ}
    (F : (polygon k).Flag) :
    cyclicVertex k (flagVertexIndex F) ∈ F.face 1 :=
  (F.strict_mono 0 1 (by decide)).1
    (flagVertex_mem_faceZero F)

theorem flagFaceZero_eq_singleton {k : ℕ}
    (F : (polygon k).Flag) :
    F.face 0 = {cyclicVertex k (flagVertexIndex F)} := by
  have hcard := flagFaceVertices_card F (0 : Fin 2)
  simp only [Fin.val_zero, zero_add] at hcard
  rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
  have hchosen :
      cyclicVertex k (flagVertexIndex F) ∈
        faceVertices (polygon k) (F.face 0) := by
    rw [mem_faceVertices]
    exact
      ⟨cyclicVertex_mem_polygonVertices k (flagVertexIndex F),
        flagVertex_mem_faceZero F⟩
  rw [hx] at hchosen
  have hchosen_eq :
      cyclicVertex k (flagVertexIndex F) = x := by
    simpa using hchosen
  have hxeq :
      x = cyclicVertex k (flagVertexIndex F) := by
    exact hchosen_eq.symm
  subst x
  rw [flagFace_eq_convexHull_faceVertices F 0, hx]
  simp

private theorem exists_flagNeighborIndex {k : ℕ}
    (F : (polygon k).Flag) :
    ∃ j : ZMod (4 * (k + 1)),
      j ≠ flagVertexIndex F ∧
        cyclicVertex k j ∈ F.face 1 := by
  have hcard := flagFaceVertices_card F (1 : Fin 2)
  norm_num at hcard
  rcases Finset.card_eq_two.mp hcard with
    ⟨x, y, hxy, hvertices⟩
  have hbase :
      cyclicVertex k (flagVertexIndex F) ∈
        faceVertices (polygon k) (F.face 1) := by
    rw [mem_faceVertices]
    exact
      ⟨cyclicVertex_mem_polygonVertices k (flagVertexIndex F),
        flagVertex_mem_faceOne F⟩
  have hxmem :
      x ∈ faceVertices (polygon k) (F.face 1) := by
    rw [hvertices]
    simp
  have hymem :
      y ∈ faceVertices (polygon k) (F.face 1) := by
    rw [hvertices]
    simp
  rw [hvertices] at hbase
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbase
  rcases hbase with hbasex | hbasey
  · have hyData :=
      (mem_faceVertices (polygon k) (F.face 1) y).mp hymem
    rcases polygonVertex_eq_cyclicVertex hyData.1 with ⟨j, hj⟩
    refine ⟨j, ?_, hj ▸ hyData.2⟩
    intro hjbase
    apply hxy
    calc
      x = cyclicVertex k (flagVertexIndex F) := hbasex.symm
      _ = cyclicVertex k j := by rw [hjbase]
      _ = y := hj.symm
  · have hxData :=
      (mem_faceVertices (polygon k) (F.face 1) x).mp hxmem
    rcases polygonVertex_eq_cyclicVertex hxData.1 with ⟨j, hj⟩
    refine ⟨j, ?_, hj ▸ hxData.2⟩
    intro hjbase
    apply hxy
    calc
      x = cyclicVertex k j := hj
      _ = cyclicVertex k (flagVertexIndex F) := by rw [hjbase]
      _ = y := hbasey

/-- The other endpoint of the edge selected by a polygon flag. -/
noncomputable def flagNeighborIndex {k : ℕ}
    (F : (polygon k).Flag) :
    ZMod (4 * (k + 1)) :=
  Classical.choose (exists_flagNeighborIndex F)

theorem flagNeighbor_ne {k : ℕ}
    (F : (polygon k).Flag) :
    flagNeighborIndex F ≠ flagVertexIndex F :=
  (Classical.choose_spec (exists_flagNeighborIndex F)).1

theorem flagNeighbor_mem_faceOne {k : ℕ}
    (F : (polygon k).Flag) :
    cyclicVertex k (flagNeighborIndex F) ∈ F.face 1 :=
  (Classical.choose_spec (exists_flagNeighborIndex F)).2

theorem flagFaceOneVertices_eq_pair {k : ℕ}
    (F : (polygon k).Flag) :
    faceVertices (polygon k) (F.face 1) =
      {cyclicVertex k (flagVertexIndex F),
        cyclicVertex k (flagNeighborIndex F)} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [mem_faceVertices]
      exact
        ⟨cyclicVertex_mem_polygonVertices k _,
          flagVertex_mem_faceOne F⟩
    · rw [mem_faceVertices]
      exact
        ⟨cyclicVertex_mem_polygonVertices k _,
          flagNeighbor_mem_faceOne F⟩
  · have hne :
        cyclicVertex k (flagVertexIndex F) ≠
          cyclicVertex k (flagNeighborIndex F) := by
      intro h
      exact flagNeighbor_ne F
        ((cyclicVertex_injective k h).symm)
    rw [flagFaceVertices_card F (1 : Fin 2)]
    simp [hne]

theorem flagFaceOne_eq_segment {k : ℕ}
    (F : (polygon k).Flag) :
    F.face 1 =
      segment ℝ
        (cyclicVertex k (flagVertexIndex F))
        (cyclicVertex k (flagNeighborIndex F)) := by
  rw [flagFace_eq_convexHull_faceVertices F 1,
    flagFaceOneVertices_eq_pair]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    convexHull_pair (𝕜 := ℝ)
      (cyclicVertex k (flagVertexIndex F))
      (cyclicVertex k (flagNeighborIndex F))

theorem flagIndices_adjacent {k : ℕ}
    (F : (polygon k).Flag) :
    flagNeighborIndex F = flagVertexIndex F + 1 ∨
      flagVertexIndex F = flagNeighborIndex F + 1 :=
  flagEdge_indices_adjacent F
    (flagVertexIndex F) (flagNeighborIndex F)
    (flagVertex_mem_faceOne F)
    (flagNeighbor_mem_faceOne F)
    (flagNeighbor_ne F).symm

private theorem map_flagFaces_of_map_endpoints {k : ℕ}
    (F G : (polygon k).Flag)
    (f : E 2 ≃ₗᵢ[ℝ] E 2)
    (hvertex :
      f (cyclicVertex k (flagVertexIndex F)) =
        cyclicVertex k (flagVertexIndex G))
    (hneighbor :
      f (cyclicVertex k (flagNeighborIndex F)) =
        cyclicVertex k (flagNeighborIndex G)) :
    ∀ r : Fin 2,
      (f : E 2 → E 2) '' F.face r = G.face r := by
  intro r
  have hr : r = (0 : Fin 2) ∨ r = (1 : Fin 2) := by
    rcases Nat.eq_zero_or_pos r.val with hzero | hpos
    · left
      apply Fin.ext
      exact hzero
    · right
      apply Fin.ext
      omega
  rcases hr with rfl | rfl
  · rw [flagFaceZero_eq_singleton F,
      flagFaceZero_eq_singleton G]
    simp [hvertex]
  · rw [flagFaceOne_eq_segment F,
      flagFaceOne_eq_segment G]
    change
      f.toAffineEquiv.toAffineMap ''
          segment ℝ
            (cyclicVertex k (flagVertexIndex F))
            (cyclicVertex k (flagNeighborIndex F)) =
        segment ℝ
          (cyclicVertex k (flagVertexIndex G))
          (cyclicVertex k (flagNeighborIndex G))
    rw [image_segment]
    change
      segment ℝ
          (f (cyclicVertex k (flagVertexIndex F)))
          (f (cyclicVertex k (flagNeighborIndex F))) =
        segment ℝ
          (cyclicVertex k (flagVertexIndex G))
          (cyclicVertex k (flagNeighborIndex G))
    rw [hvertex, hneighbor]

/-- Every polygon in the chosen infinite family is regular. -/
theorem polygon_isRegular (k : ℕ) :
    (polygon k).IsRegular := by
  refine ⟨polygon_isFullDim k, ?_⟩
  intro F G
  rcases flagIndices_adjacent F with hF | hF <;>
    rcases flagIndices_adjacent G with hG | hG
  · let f :=
      cyclicRotation k
        (flagVertexIndex G - flagVertexIndex F)
    refine
      ⟨f.toAffineIsometryEquiv,
        cyclicRotation_isSymmetry k
          (flagVertexIndex G - flagVertexIndex F),
        map_flagFaces_of_map_endpoints F G f ?_ ?_⟩
    · rw [cyclicRotation_cyclicVertex]
      apply congrArg (cyclicVertex k)
      abel
    · rw [cyclicRotation_cyclicVertex, hF, hG]
      apply congrArg (cyclicVertex k)
      abel
  · let f :=
      cyclicReflection k
        (flagVertexIndex G + flagVertexIndex F)
    refine
      ⟨f.toAffineIsometryEquiv,
        cyclicReflection_isSymmetry k
          (flagVertexIndex G + flagVertexIndex F),
        map_flagFaces_of_map_endpoints F G f ?_ ?_⟩
    · rw [cyclicReflection_cyclicVertex]
      apply congrArg (cyclicVertex k)
      abel
    · rw [cyclicReflection_cyclicVertex, hF, hG]
      apply congrArg (cyclicVertex k)
      abel
  · let f :=
      cyclicReflection k
        (flagVertexIndex G + flagVertexIndex F)
    refine
      ⟨f.toAffineIsometryEquiv,
        cyclicReflection_isSymmetry k
          (flagVertexIndex G + flagVertexIndex F),
        map_flagFaces_of_map_endpoints F G f ?_ ?_⟩
    · rw [cyclicReflection_cyclicVertex]
      apply congrArg (cyclicVertex k)
      abel
    · rw [cyclicReflection_cyclicVertex, hF, hG]
      apply congrArg (cyclicVertex k)
      abel
  · let f :=
      cyclicRotation k
        (flagVertexIndex G - flagVertexIndex F)
    refine
      ⟨f.toAffineIsometryEquiv,
        cyclicRotation_isSymmetry k
          (flagVertexIndex G - flagVertexIndex F),
        map_flagFaces_of_map_endpoints F G f ?_ ?_⟩
    · rw [cyclicRotation_cyclicVertex]
      apply congrArg (cyclicVertex k)
      abel
    · rw [cyclicRotation_cyclicVertex, hF, hG]
      apply congrArg (cyclicVertex k)
      abel

/-- A polygon from the infinite family as a regular-polytope subtype. -/
noncomputable def regularPolygon (k : ℕ) :
    regularPolytopes 2 :=
  ⟨polygon k, polygon_isRegular k⟩

@[simp]
theorem regularPolygon_vertices_card (k : ℕ) :
    (regularPolygon k).1.vertices.card = 4 * (k + 1) :=
  polygon_vertices_card k

theorem regularPolygon_vertex_cards_injective :
    Function.Injective
      (fun k => (regularPolygon k).1.vertices.card) := by
  intro i j hij
  simp only [regularPolygon_vertices_card] at hij
  omega

/-- There are infinitely many polygon similarity classes. -/
theorem platonicCount_two_eq_top :
    platonicCount 2 = ⊤ :=
  platonicCount_eq_top_of_injective_vertex_cards
    regularPolygon regularPolygon_vertex_cards_injective

end Submission.PolygonRegular
