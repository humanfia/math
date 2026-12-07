import Submission.FlagChains

noncomputable section

namespace Submission.SimplexRegular

open LeanEval.Geometry.SchlafliClassification
open Submission.FlagChains
open Submission.SimplexFaces
open Submission.SimplexModels

open scoped Topology

/-- The maximal chain of vertex subsets encoded by a simplex flag. -/
noncomputable def flagChain {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F : (ofAffineBasis b).Flag) :
    FullChain d where
  sets := flagVertexIndices b F
  card_sets := flagVertexIndices_card b F
  mono_sets := fun {_ _} => flagVertexIndices_mono b F

/-- The vertex permutation carrying one simplex flag to another. -/
noncomputable def flagPermutation {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F G : (ofAffineBasis b).Flag) :
    Equiv.Perm (Fin (d + 1)) :=
  FullChain.chainEquiv (flagChain b F) (flagChain b G)

theorem image_flagVertexIndices_flagPermutation {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ
      (LeanEval.Geometry.SchlafliClassification.E d))
    (F G : (ofAffineBasis b).Flag) (k : Fin d) :
    (flagVertexIndices b F k).image (flagPermutation b F G) =
      flagVertexIndices b G k := by
  have h :=
    FullChain.image_extended_chainEquiv
      (flagChain b F) (flagChain b G) k.castSucc
  simpa [flagChain, flagPermutation, FullChain.extended] using h

private theorem image_indexed_vertices (d : ℕ)
    (σ : Equiv.Perm (Fin (d + 1))) (s : Finset (Fin (d + 1))) :
    (regularAffineBasisPermutation d σ :
        LeanEval.Geometry.SchlafliClassification.E d →
          LeanEval.Geometry.SchlafliClassification.E d) ''
        ((s.image (regularAffineBasis d) : Finset
          (LeanEval.Geometry.SchlafliClassification.E d)) :
            Set (LeanEval.Geometry.SchlafliClassification.E d)) =
      (((s.image σ).image (regularAffineBasis d) : Finset
        (LeanEval.Geometry.SchlafliClassification.E d)) :
          Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
  classical
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact
      ⟨σ i, ⟨i, hi, rfl⟩,
        (regularAffineBasisPermutation_apply d σ i).symm⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact
      ⟨regularAffineBasis d i, ⟨i, hi, rfl⟩,
        regularAffineBasisPermutation_apply d σ i⟩

private theorem image_convexHull_indexed_vertices (d : ℕ)
    (σ : Equiv.Perm (Fin (d + 1))) (s : Finset (Fin (d + 1))) :
    (regularAffineBasisPermutation d σ :
        LeanEval.Geometry.SchlafliClassification.E d →
          LeanEval.Geometry.SchlafliClassification.E d) ''
        convexHull ℝ
          ((s.image (regularAffineBasis d) : Finset
            (LeanEval.Geometry.SchlafliClassification.E d)) :
              Set (LeanEval.Geometry.SchlafliClassification.E d)) =
      convexHull ℝ
        (((s.image σ).image (regularAffineBasis d) : Finset
          (LeanEval.Geometry.SchlafliClassification.E d)) :
            Set (LeanEval.Geometry.SchlafliClassification.E d)) := by
  rw [show
      (regularAffineBasisPermutation d σ :
          LeanEval.Geometry.SchlafliClassification.E d →
            LeanEval.Geometry.SchlafliClassification.E d) ''
          convexHull ℝ
            ((s.image (regularAffineBasis d) : Finset
              (LeanEval.Geometry.SchlafliClassification.E d)) :
                Set (LeanEval.Geometry.SchlafliClassification.E d)) =
        (regularAffineBasisPermutation d σ).toAffineEquiv.toAffineMap ''
          convexHull ℝ
            ((s.image (regularAffineBasis d) : Finset
              (LeanEval.Geometry.SchlafliClassification.E d)) :
                Set (LeanEval.Geometry.SchlafliClassification.E d)) by rfl,
    AffineMap.image_convexHull]
  apply congrArg (convexHull ℝ)
  change
    (regularAffineBasisPermutation d σ :
        LeanEval.Geometry.SchlafliClassification.E d →
          LeanEval.Geometry.SchlafliClassification.E d) ''
        ((s.image (regularAffineBasis d) : Finset
          (LeanEval.Geometry.SchlafliClassification.E d)) :
            Set (LeanEval.Geometry.SchlafliClassification.E d)) =
      (((s.image σ).image (regularAffineBasis d) : Finset
        (LeanEval.Geometry.SchlafliClassification.E d)) :
          Set (LeanEval.Geometry.SchlafliClassification.E d))
  exact image_indexed_vertices d σ s

/-- The centered affine-basis simplex is regular: the permutation carrying
the vertex chain of one flag to that of another is realized by an affine
isometry of the simplex. -/
theorem regularSimplex_isRegular (d : ℕ) :
    (regularSimplex d).IsRegular := by
  refine ⟨regularSimplex_isFullDim d, ?_⟩
  intro F G
  let σ := flagPermutation (regularAffineBasis d) F G
  refine
    ⟨regularAffineBasisPermutation d σ,
      regularSimplex_permutation_isSymmetry d σ, ?_⟩
  intro k
  rw [flag_face_eq_convexHull_vertices (regularAffineBasis d) F k,
    flag_face_eq_convexHull_vertices (regularAffineBasis d) G k,
    image_convexHull_indexed_vertices]
  rw [image_flagVertexIndices_flagPermutation
    (regularAffineBasis d) F G k]

/-- The regular simplex as an element of the benchmark's subtype of
regular polytopes. -/
noncomputable def regularSimplexAsRegular (d : ℕ) :
    regularPolytopes d :=
  ⟨regularSimplex d, regularSimplex_isRegular d⟩

@[simp]
theorem regularSimplexAsRegular_vertices_card (d : ℕ) :
    (regularSimplexAsRegular d).1.vertices.card = d + 1 :=
  regularSimplex_vertices_card d

end Submission.SimplexRegular
