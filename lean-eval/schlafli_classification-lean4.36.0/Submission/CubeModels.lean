import Submission.Similarity

noncomputable section

namespace Submission.CubeModels

open LeanEval.Geometry.SchlafliClassification
open Submission.Similarity

open scoped Topology

/-- The two endpoints used in the coordinate model of a hypercube. -/
noncomputable def signFinset : Finset ℝ := {-1, 1}

/-- All sign vectors in the function-space model of a hypercube. -/
noncomputable def functionCubeVertices (d : ℕ) :
    Finset (Fin d → ℝ) :=
  Fintype.piFinset fun _ => signFinset

/-- The canonical affine equivalence from coordinate functions to the
benchmark's Euclidean model space. -/
noncomputable def functionToEuclidean (d : ℕ) :
    (Fin d → ℝ) ≃ᵃ[ℝ]
      LeanEval.Geometry.SchlafliClassification.E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toAffineEquiv

/-- The vertices of the centered `d`-dimensional hypercube. -/
noncomputable def cubeVertices (d : ℕ) :
    Finset (LeanEval.Geometry.SchlafliClassification.E d) :=
  (functionCubeVertices d).image (functionToEuclidean d)

@[simp]
theorem coe_functionCubeVertices (d : ℕ) :
    (functionCubeVertices d : Set (Fin d → ℝ)) =
      Set.univ.pi fun _ => ({-1, 1} : Set ℝ) := by
  simp [functionCubeVertices, signFinset]

@[simp]
theorem coe_cubeVertices (d : ℕ) :
    (cubeVertices d :
        Set (LeanEval.Geometry.SchlafliClassification.E d)) =
      functionToEuclidean d ''
        (Set.univ.pi fun _ => ({-1, 1} : Set ℝ)) := by
  rw [cubeVertices, Finset.coe_image, coe_functionCubeVertices]

theorem convexHull_signs :
    convexHull ℝ ({-1, 1} : Set ℝ) = Set.Icc (-1) 1 := by
  rw [convexHull_pair, segment_eq_Icc]
  norm_num

theorem functionCubeVertices_eq_extremePoints (d : ℕ) :
    (functionCubeVertices d : Set (Fin d → ℝ)) =
      Set.extremePoints ℝ
        (convexHull ℝ (functionCubeVertices d : Set (Fin d → ℝ))) := by
  rw [coe_functionCubeVertices, convexHull_pi, extremePoints_pi]
  simp

/-- The centered coordinate hypercube as a convex polytope. -/
noncomputable def cube (d : ℕ) : ConvexPolytope d where
  vertices := cubeVertices d
  vertices_nonempty := by
    refine ⟨functionToEuclidean d (fun _ => 1), ?_⟩
    simp [cubeVertices, functionCubeVertices, signFinset]
  vertices_eq_extremePoints := by
    let e := functionToEuclidean d
    calc
      (cubeVertices d :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) =
          e '' (functionCubeVertices d : Set (Fin d → ℝ)) := by
            simp [e]
      _ = e '' Set.extremePoints ℝ
          (convexHull ℝ
            (functionCubeVertices d : Set (Fin d → ℝ))) := by
            exact congrArg (fun s => e '' s)
              (functionCubeVertices_eq_extremePoints d)
      _ = Set.extremePoints ℝ
          (e '' convexHull ℝ
            (functionCubeVertices d : Set (Fin d → ℝ))) :=
            affineEquiv_image_extremePoints e _
      _ = Set.extremePoints ℝ
          (convexHull ℝ
            (e '' (functionCubeVertices d : Set (Fin d → ℝ)))) := by
            exact congrArg (Set.extremePoints ℝ)
              (e.toAffineMap.image_convexHull
                (functionCubeVertices d : Set (Fin d → ℝ)))
      _ = Set.extremePoints ℝ
          (convexHull ℝ
            (cubeVertices d :
              Set (LeanEval.Geometry.SchlafliClassification.E d))) := by
            simp [e]

theorem cube_toSet (d : ℕ) :
    (cube d).toSet =
      functionToEuclidean d ''
        (Set.univ.pi fun _ : Fin d => Set.Icc (-1) 1) := by
  rw [ConvexPolytope.toSet, cube, coe_cubeVertices]
  calc
    convexHull ℝ
        (functionToEuclidean d ''
          (Set.univ.pi fun _ : Fin d => ({-1, 1} : Set ℝ))) =
        functionToEuclidean d ''
          convexHull ℝ
            (Set.univ.pi fun _ : Fin d => ({-1, 1} : Set ℝ)) :=
      ((functionToEuclidean d).toAffineMap.image_convexHull _).symm
    _ = functionToEuclidean d ''
        (Set.univ.pi fun _ : Fin d => Set.Icc (-1) 1) := by
      rw [convexHull_pi]
      simp

private theorem functionCube_interior_nonempty (d : ℕ) :
    (interior
      (Set.univ.pi fun _ : Fin d =>
        Set.Icc (-1 : ℝ) 1)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [interior_pi_set Set.finite_univ]
  rw [Set.mem_univ_pi]
  intro i
  rw [interior_Icc]
  norm_num

set_option maxHeartbeats 800000 in
theorem cube_isFullDim (d : ℕ) :
    (cube d).IsFullDim := by
  have hinterior :
      (interior (cube d).toSet).Nonempty := by
    let e :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph
    rw [cube_toSet,
      show functionToEuclidean d ''
          (Set.univ.pi fun _ : Fin d => Set.Icc (-1) 1) =
        e '' (Set.univ.pi fun _ : Fin d => Set.Icc (-1) 1) by rfl,
      ← e.image_interior]
    exact (functionCube_interior_nonempty d).image (functionToEuclidean d)
  have hconvex : Convex ℝ (cube d).toSet := by
    exact convex_convexHull ℝ
      ((cube d).vertices :
        Set (LeanEval.Geometry.SchlafliClassification.E d))
  have haff :
      affineSpan ℝ (cube d).toSet = ⊤ :=
    hconvex.interior_nonempty_iff_affineSpan_eq_top.mp hinterior
  have hvec :
      vectorSpan ℝ (cube d).toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ
      (LeanEval.Geometry.SchlafliClassification.E d)
      (LeanEval.Geometry.SchlafliClassification.E d) haff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

@[simp]
theorem cube_vertices_card (d : ℕ) :
    (cube d).vertices.card = 2 ^ d := by
  change (cubeVertices d).card = 2 ^ d
  rw [cubeVertices,
    Finset.card_image_of_injective _ (functionToEuclidean d).injective,
    functionCubeVertices, Fintype.card_piFinset_const]
  norm_num [signFinset]

end Submission.CubeModels
