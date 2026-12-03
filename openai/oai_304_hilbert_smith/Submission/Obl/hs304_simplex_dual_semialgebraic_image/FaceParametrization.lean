-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/FaceParametrization.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.BallSimplexModel
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.GraphRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_polyhedral_sphere_approx

noncomputable section

/-- A face has an affine parametrization by a full simplex in its intrinsic
dimension. The simplex is centered for the compatible ball model. -/
structure FaceSimplexData {N : ℕ} (s : Finset (Fin N → ℝ)) where
  m : ℕ
  basis : AffineBasis (Fin (m + 1)) ℝ (Fin m → ℝ)
  centered : (0 : Fin m → ℝ) ∈ interior (convexHull ℝ (Set.range basis))
  vertices : Fin (m + 1) → (Fin N → ℝ)
  independent : AffineIndependent ℝ vertices
  range_vertices : Set.range vertices = (s : Set (Fin N → ℝ))

def faceSimplexData {N : ℕ} (s : Finset (Fin N → ℝ)) (hne : s.Nonempty)
    (hs : AffineIndependent ℝ ((↑) : s → (Fin N → ℝ))) : FaceSimplexData s := by
  classical
  apply Classical.choice
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  obtain ⟨b, hb⟩ := exists_centered_affineBasis m
  let e : Fin (m + 1) ≃ s := Fintype.equivOfCardEq (by simpa using hm.symm)
  refine ⟨⟨m, b, hb, (fun i => (e i).val), (affineIndependent_equiv e).mpr hs, ?_⟩⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

namespace FaceSimplexData

variable {N : ℕ} {s : Finset (Fin N → ℝ)} (D : FaceSimplexData s)

def affineMap : (Fin D.m → ℝ) →ᵃ[ℝ] (Fin N → ℝ) :=
  simplexAffineMap D.basis D.vertices

lemma image_full : D.affineMap '' (fullSimplexComplex D.basis).space =
    convexHull ℝ (s : Set (Fin N → ℝ)) := by
  rw [affineMap, simplexAffineMap_image, D.range_vertices]

def hullHomeomorph : ↥(fullSimplexComplex D.basis).space ≃ₜ
    convexHull ℝ (s : Set (Fin N → ℝ)) :=
  (simplexHullHomeomorph D.basis D.vertices D.independent).trans
    (Homeomorph.setCongr (congrArg (convexHull ℝ) D.range_vertices))

lemma hullHomeomorph_apply (x : ↥(fullSimplexComplex D.basis).space) :
    (D.hullHomeomorph x).val = D.affineMap x.val := rfl

lemma mapsTo (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hs : s ∈ K.faces) :
    Set.MapsTo D.affineMap (fullSimplexComplex D.basis).space K.space := by
  intro x hx
  exact K.convexHull_subset_space hs (D.image_full ▸ Set.mem_image_of_mem D.affineMap hx)

def toSource (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hs : s ∈ K.faces) :
    C(↥(fullSimplexComplex D.basis).space, ↥K.space) :=
  polyhedronAffineMap _ K D.affineMap (D.mapsTo K hs)

lemma toSource_apply (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hs : s ∈ K.faces) (x : ↥(fullSimplexComplex D.basis).space) :
    (D.toSource K hs x).val = D.affineMap x.val := rfl

/-- The source map on a face has the original semialgebraic graph, pulled
back by the affine parametrization. -/
lemma graph_polynomial {d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hs : s ∈ K.faces)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    PolynomialSet (Fin D.m ⊕ Fin (d + 1))
      (sphereGraph (fullSimplexComplex D.basis) (f.comp (D.toSource K hs))) :=
  polynomialSet_graph_affine _ K (fullSimplexComplex_faces_finite D.basis)
    D.affineMap (D.mapsTo K hs) f hf

lemma boundary_graph_polynomial {d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hs : s ∈ K.faces)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    PolynomialSet (Fin D.m ⊕ Fin (d + 1))
      (sphereGraph (boundaryComplex D.basis)
        ((f.comp (D.toSource K hs)).comp
          (polyhedronInclusion _ _ (simplexBoundary_subset D.basis)))) :=
  polynomialSet_graph_restrict _ _ (boundaryComplex_faces_finite D.basis)
    (simplexBoundary_subset D.basis) _ (D.graph_polynomial K hs f hf)

end FaceSimplexData
end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
