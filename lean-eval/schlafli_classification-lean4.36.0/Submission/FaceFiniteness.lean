import Submission.PolytopeFaces

noncomputable section

namespace Submission.FaceFiniteness

open LeanEval.Geometry.SchlafliClassification
open Submission.PolytopeFaces

/-- The type of nonempty exposed faces of a fixed polytope. -/
def Face {d : ℕ} (P : ConvexPolytope d) :=
  {F : Set (E d) // P.IsFace F}

/-- Faces inherit the inclusion order from their underlying sets. -/
instance facePartialOrder {d : ℕ} (P : ConvexPolytope d) :
    PartialOrder (Face P) :=
  PartialOrder.lift (fun F : Face P => F.1) Subtype.val_injective

/-- Two faces with the same vertex set are equal. -/
theorem face_eq_of_faceVertices_eq {d : ℕ}
    (P : ConvexPolytope d) {F G : Set (E d)}
    (hF : P.IsFace F) (hG : P.IsFace G)
    (hvertices : faceVertices P F = faceVertices P G) :
    F = G := by
  calc
    F = convexHull ℝ (faceVertices P F : Set (E d)) :=
      exposedFace_eq_convexHull_faceVertices P hF.1 hF.2
    _ = convexHull ℝ (faceVertices P G : Set (E d)) := by
      rw [hvertices]
    _ = G :=
      (exposedFace_eq_convexHull_faceVertices P hG.1 hG.2).symm

/-- Encode a face by the subset of the fixed vertex finset that it
contains. -/
noncomputable def faceVertexMask {d : ℕ}
    (P : ConvexPolytope d) :
    Face P → ↥P.vertices.powerset :=
  fun F =>
    ⟨faceVertices P F.1, by
      rw [Finset.mem_powerset]
      intro x hx
      exact ((mem_faceVertices P F.1 x).1 hx).1⟩

theorem faceVertexMask_injective {d : ℕ}
    (P : ConvexPolytope d) :
    Function.Injective (faceVertexMask P) := by
  intro F G h
  apply Subtype.ext
  apply face_eq_of_faceVertices_eq P F.2 G.2
  have hval := congrArg Subtype.val h
  simpa [faceVertexMask] using hval

/-- A finite polytope has only finitely many nonempty exposed faces. -/
theorem finite_face {d : ℕ} (P : ConvexPolytope d) :
    Finite (Face P) :=
  Finite.of_injective (faceVertexMask P)
    (faceVertexMask_injective P)

noncomputable instance face_finite {d : ℕ}
    (P : ConvexPolytope d) :
    Finite (Face P) :=
  finite_face P

/-- Strict inclusion of faces strictly enlarges the contained vertex
finset. -/
theorem faceVertices_ssubset {d : ℕ}
    (P : ConvexPolytope d) {F G : Set (E d)}
    (hF : P.IsFace F) (hG : P.IsFace G)
    (hFG : F ⊂ G) :
    faceVertices P F ⊂ faceVertices P G := by
  have hsub :
      faceVertices P F ⊆ faceVertices P G := by
    intro x hx
    rw [mem_faceVertices] at hx ⊢
    exact ⟨hx.1, hFG.1 hx.2⟩
  refine ⟨hsub, ?_⟩
  intro hreverse
  have hvertices :
      faceVertices P F = faceVertices P G :=
    Finset.Subset.antisymm hsub hreverse
  apply hFG.2
  rw [face_eq_of_faceVertices_eq P hF hG hvertices]

theorem faceVertices_card_lt {d : ℕ}
    (P : ConvexPolytope d) {F G : Set (E d)}
    (hF : P.IsFace F) (hG : P.IsFace G)
    (hFG : F ⊂ G) :
    (faceVertices P F).card <
      (faceVertices P G).card :=
  Finset.card_lt_card (faceVertices_ssubset P hF hG hFG)

/-- Affine dimension is monotone under set inclusion. -/
theorem faceDim_mono {d : ℕ} {F G : Set (E d)}
    (hFG : F ⊆ G) :
    ConvexPolytope.faceDim F ≤
      ConvexPolytope.faceDim G := by
  unfold ConvexPolytope.faceDim
  exact Submodule.finrank_mono (vectorSpan_mono ℝ hFG)

/-- Encode a flag by the vertex masks of all faces in its chain. -/
noncomputable def flagFaceMasks {d : ℕ}
    (P : ConvexPolytope d) :
    P.Flag → (Fin d → ↥P.vertices.powerset) :=
  fun F k =>
    faceVertexMask P ⟨F.face k, F.isFace k⟩

theorem flagFaceMasks_injective {d : ℕ}
    (P : ConvexPolytope d) :
    Function.Injective (flagFaceMasks P) := by
  intro F G h
  have hfaces : ∀ k, F.face k = G.face k := by
    intro k
    apply face_eq_of_faceVertices_eq P (F.isFace k) (G.isFace k)
    have hk := congrFun h k
    have hval := congrArg Subtype.val hk
    simpa [flagFaceMasks, faceVertexMask] using hval
  cases F with
  | mk Fface FisFace Fdim Fmono =>
      cases G with
      | mk Gface GisFace Gdim Gmono =>
          simp only at hfaces
          have hface : Fface = Gface := funext hfaces
          subst Gface
          rfl

/-- The complete flag type is finite, whether or not it is inhabited. -/
theorem finite_flag {d : ℕ} (P : ConvexPolytope d) :
    Finite P.Flag :=
  Finite.of_injective (flagFaceMasks P)
    (flagFaceMasks_injective P)

noncomputable instance flag_finite {d : ℕ}
    (P : ConvexPolytope d) :
    Finite P.Flag :=
  finite_flag P

end Submission.FaceFiniteness
