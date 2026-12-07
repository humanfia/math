import Submission.CrossChains

noncomputable section

namespace Submission.CrossRegular

open LeanEval.Geometry.SchlafliClassification
open Submission.CrossModels
open Submission.CrossFaces
open Submission.CrossChains

/-- The one-dimensional sign change matching the selected final facets
of two cross-polytope flags. -/
noncomputable def coordinateFlip {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (i : Fin (n + 1)) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if (topLabel F i).2 =
      (topLabel G (flagCoordinateEquiv F G i)).2 then
    LinearIsometryEquiv.refl ℝ ℝ
  else
    LinearIsometryEquiv.neg ℝ

/-- The Boolean sign label after the chosen coordinate flip. -/
noncomputable def mappedSign {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (i : Fin (n + 1)) (b : Bool) : Bool :=
  if (topLabel F i).2 =
      (topLabel G (flagCoordinateEquiv F G i)).2 then
    b
  else
    !b

@[simp]
theorem coordinateFlip_signValue {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (i : Fin (n + 1)) (b : Bool) :
    coordinateFlip F G i (signValue b) =
      signValue (mappedSign F G i b) := by
  rw [coordinateFlip, mappedSign]
  split_ifs <;> cases b <;> simp

noncomputable def signedCoordinateIsometry {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag) :
    E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => coordinateFlip F G i)

/-- The signed coordinate permutation induced by two cross-polytope
flags. -/
noncomputable def flagLinearIsometry {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag) :
    E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) :=
  (signedCoordinateIsometry F G).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (flagCoordinateEquiv F G))

/-- The signed label induced by the same coordinate transformation. -/
noncomputable def mappedLabel {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (p : Fin (n + 1) × Bool) :
    Fin (n + 1) × Bool :=
  (flagCoordinateEquiv F G p.1,
    mappedSign F G p.1 p.2)

@[simp]
theorem flagLinearIsometry_signedBasisVertex {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (p : Fin (n + 1) × Bool) :
    flagLinearIsometry F G (signedBasisVertex p) =
      signedBasisVertex (mappedLabel F G p) := by
  rw [flagLinearIsometry, LinearIsometryEquiv.trans_apply,
    signedCoordinateIsometry,
    signedBasisVertex,
    LinearIsometryEquiv.piLpCongrRight_single,
    LinearIsometryEquiv.piLpCongrLeft_single]
  simp [signedBasisVertex, mappedLabel]

/-- On the selected final facet, the label map carries the chosen source
label to the chosen target label. -/
theorem mappedLabel_topLabel {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (i : Fin (n + 1)) :
    mappedLabel F G (topLabel F i) =
      topLabel G (flagCoordinateEquiv F G i) := by
  apply Prod.ext
  · simp [mappedLabel]
  · change
      mappedSign F G i (topLabel F i).2 =
        (topLabel G (flagCoordinateEquiv F G i)).2
    rw [mappedSign]
    split_ifs with h
    · exact h
    · cases hs : (topLabel F i).2 <;>
        cases ht :
            (topLabel G
              (flagCoordinateEquiv F G i)).2 <;>
          simp_all

private theorem mappedLabel_mem_target_face {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) (p : Fin (n + 1) × Bool)
    (hp : p ∈ faceSignedIndices (F.face k)) :
    mappedLabel F G p ∈
      faceSignedIndices (G.face k) := by
  have hpFace :
      signedBasisVertex p ∈ F.face k :=
    (mem_faceSignedIndices _ _).1 hp
  have hpCoord :
      p.1 ∈ flagCoordinates F k :=
    (mem_flagCoordinates F k p.1).2
      ⟨p.2, hpFace⟩
  have htargetCoord :
      flagCoordinateEquiv F G p.1 ∈
        flagCoordinates G k := by
    rw [← image_flagCoordinates_flagCoordinateEquiv F G k]
    exact Finset.mem_image.mpr ⟨p.1, hpCoord, rfl⟩
  have hpTop :
      topLabel F p.1 = p :=
    topLabel_eq_of_mem_face F k p hpFace
  have htargetFace :
      signedBasisVertex
          (topLabel G (flagCoordinateEquiv F G p.1)) ∈
        G.face k :=
    (topLabel_mem_face_iff G k _).2 htargetCoord
  apply (mem_faceSignedIndices _ _).2
  rw [← mappedLabel_topLabel F G p.1, hpTop] at htargetFace
  exact htargetFace

/-- The Euclidean signed permutation maps the finite vertex set of every
source flag face exactly to the target face's vertex set. -/
theorem image_faceSignedVertices {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) :
    ((faceSignedIndices (F.face k)).image signedBasisVertex).image
        (flagLinearIsometry F G) =
      (faceSignedIndices (G.face k)).image
        signedBasisVertex := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    rw [flagLinearIsometry_signedBasisVertex]
    exact Finset.mem_image.mpr
      ⟨mappedLabel F G p,
        mappedLabel_mem_target_face F G k p hp, rfl⟩
  · rw [
      Finset.card_image_of_injective _
        signedBasisVertex_injective,
      flagFaceSignedIndices_card
        (Nat.succ_pos n) G k,
      Finset.card_image_of_injective _
        (flagLinearIsometry F G).injective,
      Finset.card_image_of_injective _
        signedBasisVertex_injective,
      flagFaceSignedIndices_card
        (Nat.succ_pos n) F k]

/-- The same signed permutation maps all cross-polytope vertices into the
vertex set. -/
private theorem image_crossVertices (n : ℕ)
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag) :
    (crossVertices (n + 1)).image (flagLinearIsometry F G) =
      crossVertices (n + 1) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
    rw [flagLinearIsometry_signedBasisVertex]
    exact signedBasisVertex_mem_crossVertices _
  · rw [Finset.card_image_of_injective _
      (flagLinearIsometry F G).injective]

private theorem image_convexHull_finset {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (s : Finset (E (n + 1))) :
    (flagLinearIsometry F G : E (n + 1) → E (n + 1)) ''
        convexHull ℝ (s : Set (E (n + 1))) =
      convexHull ℝ
        ((s.image (flagLinearIsometry F G) :
          Finset (E (n + 1))) : Set (E (n + 1))) := by
  rw [show
      (flagLinearIsometry F G : E (n + 1) → E (n + 1)) ''
          convexHull ℝ (s : Set (E (n + 1))) =
        (flagLinearIsometry F G).toAffineEquiv.toAffineMap ''
          convexHull ℝ (s : Set (E (n + 1))) by rfl,
    AffineMap.image_convexHull]
  congr
  ext x
  simp

/-- Every positive-dimensional coordinate cross-polytope is regular. -/
theorem regularCrossPolytope_isRegular (n : ℕ) :
    (crossPolytope (n + 1) (Nat.succ_pos n)).IsRegular := by
  refine
    ⟨crossPolytope_isFullDim (n + 1) (Nat.succ_pos n), ?_⟩
  intro F G
  let φ : ConvexPolytope.Isom (n + 1) :=
    (flagLinearIsometry F G).toAffineIsometryEquiv
  refine ⟨φ, ?_, ?_⟩
  · rw [ConvexPolytope.isSymmetry,
      crossPolytope_toSet]
    change
      (flagLinearIsometry F G :
          E (n + 1) → E (n + 1)) ''
          convexHull ℝ
            (crossVertices (n + 1) :
              Set (E (n + 1))) =
        convexHull ℝ
          (crossVertices (n + 1) :
            Set (E (n + 1)))
    rw [image_convexHull_finset, image_crossVertices]
  · intro k
    rw [flagFace_eq_convexHull_signedVertices
        (Nat.succ_pos n) F k,
      flagFace_eq_convexHull_signedVertices
        (Nat.succ_pos n) G k]
    change
      (flagLinearIsometry F G :
          E (n + 1) → E (n + 1)) ''
          convexHull ℝ
            (((faceSignedIndices (F.face k)).image
              signedBasisVertex : Finset (E (n + 1))) :
                Set (E (n + 1))) =
        convexHull ℝ
          (((faceSignedIndices (G.face k)).image
            signedBasisVertex : Finset (E (n + 1))) :
              Set (E (n + 1)))
    rw [image_convexHull_finset,
      image_faceSignedVertices]

/-- The regular cross-polytope as a regular-polytope subtype in successor
dimension. -/
noncomputable def regularCrossPolytopeAsRegular (n : ℕ) :
    regularPolytopes (n + 1) :=
  ⟨crossPolytope (n + 1) (Nat.succ_pos n),
    regularCrossPolytope_isRegular n⟩

@[simp]
theorem regularCrossPolytopeAsRegular_vertices_card (n : ℕ) :
    (regularCrossPolytopeAsRegular n).1.vertices.card =
      2 * (n + 1) :=
  crossPolytope_vertices_card (n + 1) (Nat.succ_pos n)

end Submission.CrossRegular
