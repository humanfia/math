import Submission.PolygonModels

namespace Submission.PolygonFaces

open LeanEval.Geometry.PlatonicClassification
open Submission.PolygonModels
open Submission.PolytopeFaces

open scoped Topology

theorem polygonVertex_norm {k : ℕ} {x : E 2}
    (hx : x ∈ polygonVertices k) :
    ‖x‖ = 1 := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  change x ∈ (polygonVertices k : Set (E 2)) at hx
  rw [coe_polygonVertices] at hx
  rcases hx with ⟨z, rfl⟩
  exact rootVertex_norm z

/-- Every face in a polygon flag is the convex hull of the polygon
vertices that it contains. -/
theorem flagFace_eq_convexHull_faceVertices {k : ℕ}
    (F : (polygon k).Flag) (i : Fin 2) :
    F.face i =
      convexHull ℝ
        (faceVertices (polygon k) (F.face i) : Set (E 2)) :=
  exposedFace_eq_convexHull_faceVertices
    (polygon k) (F.isFace i).1 (F.isFace i).2

theorem flagFaceVertices_nonempty {k : ℕ}
    (F : (polygon k).Flag) (i : Fin 2) :
    (faceVertices (polygon k) (F.face i)).Nonempty :=
  faceVertices_nonempty
    (polygon k) (F.isFace i).1 (F.isFace i).2

private theorem no_three_collinear_polygonVertices {k : ℕ}
    {x y z : E 2}
    (hx : x ∈ polygonVertices k)
    (hy : y ∈ polygonVertices k)
    (hz : z ∈ polygonVertices k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬Collinear ℝ ({x, y, z} : Set (E 2)) := by
  intro hcol
  have hnx : ‖x‖ = 1 := polygonVertex_norm hx
  have hny : ‖y‖ = 1 := polygonVertex_norm hy
  have hnz : ‖z‖ = 1 := polygonVertex_norm hz
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hs : Sbtw ℝ x y z := ⟨h, hxy.symm, hyz⟩
    have hlt := hs.dist_lt_max_dist (0 : E 2)
    simp only [dist_zero_right, hnx, hny, hnz, max_self] at hlt
    exact (lt_irrefl 1 hlt)
  · have hs : Sbtw ℝ y z x := ⟨h, hyz.symm, hxz.symm⟩
    have hlt := hs.dist_lt_max_dist (0 : E 2)
    simp only [dist_zero_right, hnx, hny, hnz, max_self] at hlt
    exact (lt_irrefl 1 hlt)
  · have hs : Sbtw ℝ z x y := ⟨h, hxz, hxy⟩
    have hlt := hs.dist_lt_max_dist (0 : E 2)
    simp only [dist_zero_right, hnx, hny, hnz, max_self] at hlt
    exact (lt_irrefl 1 hlt)

private theorem rankZero_faceVertices_card {k : ℕ}
    (F : (polygon k).Flag) :
    (faceVertices (polygon k) (F.face 0)).card = 1 := by
  have hdim := F.dim_eq (0 : Fin 2)
  have hspan :
      vectorSpan ℝ (F.face 0) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    simpa [ConvexPolytope.faceDim] using hdim
  have hsub : (F.face 0).Subsingleton :=
    (vectorSpan_eq_bot_iff_subsingleton ℝ).mp hspan
  have hle :
      (faceVertices (polygon k) (F.face 0)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    exact hsub
      ((mem_faceVertices (polygon k) (F.face 0) x).mp hx).2
      ((mem_faceVertices (polygon k) (F.face 0) y).mp hy).2
  have hpos :
      0 < (faceVertices (polygon k) (F.face 0)).card :=
    Finset.card_pos.mpr (flagFaceVertices_nonempty F 0)
  omega

private theorem rankOne_faceVertices_card_le {k : ℕ}
    (F : (polygon k).Flag) :
    (faceVertices (polygon k) (F.face 1)).card ≤ 2 := by
  by_contra h
  have hlt :
      2 < (faceVertices (polygon k) (F.face 1)).card := by
    omega
  rcases Finset.two_lt_card.mp hlt with
    ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
  have hxData :=
    (mem_faceVertices (polygon k) (F.face 1) x).mp hx
  have hyData :=
    (mem_faceVertices (polygon k) (F.face 1) y).mp hy
  have hzData :=
    (mem_faceVertices (polygon k) (F.face 1) z).mp hz
  have hfaceCollinear :
      Collinear ℝ (F.face 1) := by
    rw [collinear_iff_finrank_le_one]
    have hdim := F.dim_eq (1 : Fin 2)
    simpa [ConvexPolytope.faceDim] using hdim.le
  have htripleCollinear :
      Collinear ℝ ({x, y, z} : Set (E 2)) := by
    apply hfaceCollinear.subset
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hxData.2
    · exact hyData.2
    · exact hzData.2
  exact no_three_collinear_polygonVertices
    hxData.1 hyData.1 hzData.1 hxy hxz hyz
    htripleCollinear

private theorem rankOne_faceVertices_card_ne_one {k : ℕ}
    (F : (polygon k).Flag) :
    (faceVertices (polygon k) (F.face 1)).card ≠ 1 := by
  intro hcard
  rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
  have hface := flagFace_eq_convexHull_faceVertices F (1 : Fin 2)
  rw [hx] at hface
  have hsingleton : F.face 1 = {x} := by
    simpa using hface
  have hdim := F.dim_eq (1 : Fin 2)
  rw [hsingleton, ConvexPolytope.faceDim,
    vectorSpan_singleton] at hdim
  simp at hdim

/-- The face at rank `i` in a polygon flag contains exactly `i+1`
vertices. -/
theorem flagFaceVertices_card {k : ℕ}
    (F : (polygon k).Flag) (i : Fin 2) :
    (faceVertices (polygon k) (F.face i)).card = i.val + 1 := by
  fin_cases i
  · simpa using rankZero_faceVertices_card F
  · change
      (faceVertices (polygon k) (F.face 1)).card = 2
    have hle := rankOne_faceVertices_card_le F
    have hne := rankOne_faceVertices_card_ne_one F
    have hpos :
        0 < (faceVertices (polygon k) (F.face 1)).card :=
      Finset.card_pos.mpr (flagFaceVertices_nonempty F 1)
    omega

theorem flagFaceVertices_mono {k : ℕ}
    (F : (polygon k).Flag) {i j : Fin 2} (hij : i ≤ j) :
    faceVertices (polygon k) (F.face i) ⊆
      faceVertices (polygon k) (F.face j) := by
  intro x hx
  rw [mem_faceVertices] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact hx.2
  · exact (F.strict_mono i j hlt).1 hx.2

end Submission.PolygonFaces
