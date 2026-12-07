import Submission.SimplexModels

noncomputable section

namespace Submission.SimplexFaces

open LeanEval.Geometry.SchlafliClassification
open Submission.SimplexModels

open scoped Topology

/-- Indices of the affine-basis vertices contained in a set. -/
noncomputable def faceVertexIndices {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : Set (LeanEval.Geometry.SchlafliClassification.E d)) :
    Finset (Fin (d + 1)) :=
  by
    classical
    exact Finset.univ.filter fun i => b i ∈ F

@[simp]
theorem mem_faceVertexIndices {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : Set (LeanEval.Geometry.SchlafliClassification.E d))
    (i : Fin (d + 1)) :
    i ∈ faceVertexIndices b F ↔ b i ∈ F := by
  classical
  simp [faceVertexIndices]

private theorem faceVertex_image_eq_inter {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : Set (LeanEval.Geometry.SchlafliClassification.E d)) :
    ((faceVertexIndices b F).image b :
      Set (LeanEval.Geometry.SchlafliClassification.E d)) =
        F ∩ Set.range b := by
  classical
  ext x
  simp only [Finset.mem_coe, Finset.mem_image, mem_faceVertexIndices,
    Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hxF, i, rfl⟩
    exact ⟨i, hxF, rfl⟩

/-- Every nonempty exposed face of an affine-basis simplex is the convex
hull of exactly those basis vertices that it contains. -/
theorem exposedFace_eq_convexHull_faceVertices {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    {F : Set (LeanEval.Geometry.SchlafliClassification.E d)}
    (hF : IsExposed ℝ (convexHull ℝ (Set.range b)) F)
    (_hFne : F.Nonempty) :
    F = convexHull ℝ
      ((faceVertexIndices b F).image b :
        Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
  let vertices : Set (LeanEval.Geometry.SchlafliClassification.E d) :=
    ((faceVertexIndices b F).image b : Finset
      (LeanEval.Geometry.SchlafliClassification.E d))
  have hpolyCompact :
      IsCompact (convexHull ℝ (Set.range b)) :=
    (Set.finite_range b).isCompact_convexHull ℝ
  have hfaceCompact : IsCompact F :=
    hF.isCompact hpolyCompact
  have hfaceConvex : Convex ℝ F :=
    hF.convex (convex_convexHull ℝ (Set.range b))
  have hextreme :
      Set.extremePoints ℝ F = vertices := by
    calc
      Set.extremePoints ℝ F =
          F ∩ Set.extremePoints ℝ (convexHull ℝ (Set.range b)) :=
        hF.isExtreme.extremePoints_eq
      _ = F ∩ Set.range b := by
        rw [← range_affineBasis_eq_extremePoints b]
      _ = vertices := by
        exact (faceVertex_image_eq_inter b F).symm
  have hKM :=
    closure_convexHull_extremePoints hfaceCompact hfaceConvex
  rw [hextreme] at hKM
  have hverticesClosed : IsClosed (convexHull ℝ vertices) :=
    ((faceVertexIndices b F).image b).finite_toSet.isClosed_convexHull ℝ
  rw [hverticesClosed.closure_eq] at hKM
  exact hKM.symm

/-- The number of vertices of a nonempty exposed simplex face is one more
than its affine dimension. -/
theorem faceDim_add_one_eq_faceVertexIndices_card {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    {F : Set (LeanEval.Geometry.SchlafliClassification.E d)}
    (hF : IsExposed ℝ (convexHull ℝ (Set.range b)) F)
    (hFne : F.Nonempty) :
    ConvexPolytope.faceDim F + 1 = (faceVertexIndices b F).card := by
  classical
  let vertices : Finset
      (LeanEval.Geometry.SchlafliClassification.E d) :=
    (faceVertexIndices b F).image b
  have hface :
      F = convexHull ℝ
        ((faceVertexIndices b F).image b :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) :=
    exposedFace_eq_convexHull_faceVertices b hF hFne
  have hverticesNonempty : vertices.Nonempty := by
    have hconvexNonempty :
        (convexHull ℝ (vertices :
          Set (LeanEval.Geometry.SchlafliClassification.E d))).Nonempty := by
      simpa only [vertices, ← hface] using hFne
    exact Finset.coe_nonempty.mp
      ((convexHull_nonempty_iff (𝕜 := ℝ)).mp hconvexNonempty)
  have hindicesNonempty : (faceVertexIndices b F).Nonempty :=
    Finset.image_nonempty.mp hverticesNonempty
  have hcardPos : 0 < (faceVertexIndices b F).card :=
    Finset.card_pos.mpr hindicesNonempty
  let n := (faceVertexIndices b F).card - 1
  have hcard : (faceVertexIndices b F).card = n + 1 := by
    dsimp only [n]
    omega
  have hfinrank :
      Module.finrank ℝ
          (vectorSpan ℝ
            ((faceVertexIndices b F).image b :
              Set (LeanEval.Geometry.SchlafliClassification.E d))) =
        n :=
    b.ind.finrank_vectorSpan_image_finset hcard
  have hspan :
      vectorSpan ℝ F =
        vectorSpan ℝ
          ((faceVertexIndices b F).image b :
            Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
    calc
      vectorSpan ℝ F =
          vectorSpan ℝ
            (convexHull ℝ
              ((faceVertexIndices b F).image b :
                Set (LeanEval.Geometry.SchlafliClassification.E d))) :=
        congrArg (vectorSpan ℝ) hface
      _ = vectorSpan ℝ
          ((faceVertexIndices b F).image b :
            Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
        rw [← direction_affineSpan, ← direction_affineSpan,
          affineSpan_convexHull]
  rw [ConvexPolytope.faceDim, hspan, hfinrank, hcard]

/-- Vertex indices attached to one face in a flag of an affine-basis
simplex. -/
noncomputable def flagVertexIndices {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : (ofAffineBasis b).Flag) (k : Fin d) :
    Finset (Fin (d + 1)) :=
  faceVertexIndices b (F.face k)

@[simp]
theorem mem_flagVertexIndices {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : (ofAffineBasis b).Flag) (k : Fin d) (i : Fin (d + 1)) :
    i ∈ flagVertexIndices b F k ↔ b i ∈ F.face k :=
  mem_faceVertexIndices b (F.face k) i

theorem flag_face_eq_convexHull_vertices {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : (ofAffineBasis b).Flag) (k : Fin d) :
    F.face k =
      convexHull ℝ
        ((flagVertexIndices b F k).image b :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
  apply exposedFace_eq_convexHull_faceVertices b
  · simpa only [ofAffineBasis_toSet] using (F.isFace k).1
  · exact (F.isFace k).2

@[simp]
theorem flagVertexIndices_card {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : (ofAffineBasis b).Flag) (k : Fin d) :
    (flagVertexIndices b F k).card = k.val + 1 := by
  have hdim :=
    faceDim_add_one_eq_faceVertexIndices_card b
      (by simpa only [ofAffineBasis_toSet] using (F.isFace k).1)
      (F.isFace k).2
  rw [F.dim_eq k] at hdim
  exact hdim.symm

theorem flagVertexIndices_mono {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : (ofAffineBasis b).Flag) {i j : Fin d} (hij : i ≤ j) :
    flagVertexIndices b F i ⊆ flagVertexIndices b F j := by
  intro x hx
  rcases hij.eq_or_lt with rfl | hij
  · exact hx
  · rw [mem_flagVertexIndices] at hx ⊢
    exact (F.strict_mono i j hij).1 hx

end Submission.SimplexFaces
