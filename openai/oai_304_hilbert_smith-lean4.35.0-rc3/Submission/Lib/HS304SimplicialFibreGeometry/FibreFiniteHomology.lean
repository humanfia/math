-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialFibreGeometry.GoodCoverVanishing
import Submission.Lib.HS304SimplicialFibreGeometry.ContractibleBasis
import Submission.Lib.HS304SimplicialFibreGeometry.LocallyConstant

/-!
# A finite good cover of every actual simplicial fibre

Source faces mapping onto the target support label the open stars. The
intersection indexed by a family of faces is empty unless their union is a
source face; in that case straight interpolation to its reweighted centre
contracts the intersection.
-/

noncomputable section

namespace Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve
open Submission.Lib.HS304SimplicialFibreGeometry.GoodCover

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local instance (f : I → J) (K : PreAbstractSimplicialComplex I) (s : Finset J) :
    Fintype (FacesOver f K s) := facesOverFinite f K s

/-- The open star of a source face, inside the literal fibre. -/
def faceStar {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) : Set (FaceFibre f (realization K) b) :=
  {x | a.val ⊆ x.val.weights.support}

theorem faceStar_eq_star {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) :
    faceStar f K b a = star f K b (centrePoint f K b a) Set.univ := by
  ext x
  change (a.val ⊆ x.val.weights.support) ↔ _
  simp only [star, centrePoint, centre_support, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  constructor
  · intro h i hi
    exact lt_of_le_of_ne (x.val.weights_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp (h hi)))
  · intro h i hi
    exact Finsupp.mem_support_iff.mpr (h i hi).ne'

theorem faceStar_isOpen {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) : IsOpen (faceStar f K b a) := by
  rw [faceStar_eq_star]
  exact star_isOpen f K b _ isOpen_univ

theorem faceStar_contractible {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) : ContractibleSpace (faceStar f K b a) := by
  rw [faceStar_eq_star]
  exact contractible_star f K b _ (convex_univ) (Set.mem_univ _)

/-- Nonempty unions of labels still map exactly onto the same target face. -/
theorem labelUnion_image {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (t : Finset (FacesOver f K s)) (ht : t.Nonempty) : (labelUnion t).image f = s := by
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    rw [← a.property.2]
    exact Finset.mem_image_of_mem f hia
  · intro hj
    obtain ⟨a, ha⟩ := ht
    rw [← a.property.2] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image_of_mem f (Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)

/-- Membership in a star intersection says exactly that the union of labels
is contained in the source support. -/
theorem mem_intersection_iff {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (t : Finset (FacesOver f K s))
    (x : FaceFibre f (realization K) b) :
    x ∈ (⋂ a ∈ t, faceStar f K b a) ↔ labelUnion t ⊆ x.val.weights.support := by
  simp only [Set.mem_iInter, faceStar, Set.mem_ofPred_eq]
  constructor
  · intro hx i hi
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    exact hx a ha hia
  · intro hx a ha i hi
    exact hx (Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)

/-- Every nonempty finite star intersection is empty or contractible. -/
theorem faceStar_intersection_good {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s)
    (t : Finset (FacesOver f K s)) (ht : t.Nonempty) :
    IsEmpty (⋂ a ∈ t, faceStar f K b a) ∨
      ContractibleSpace (⋂ a ∈ t, faceStar f K b a) := by
  classical
  by_cases hface : labelUnion t ∈ K.faces
  · let a : FacesOver f K s := ⟨labelUnion t, hface, labelUnion_image f K t ht⟩
    have hEq : (⋂ c ∈ t, faceStar f K b c) = faceStar f K b a := by
      ext x
      exact mem_intersection_iff f K b t x
    right
    rw [hEq]
    exact faceStar_contractible f K b a
  · left
    refine ⟨fun x => hface ?_⟩
    exact (K.isRelLowerSet_faces x.val.property.1).2
      ((mem_intersection_iff f K b t x.val).mp x.property) (labelUnion_nonempty ht)

/-- The finite collection of all source-face stars covers the fibre, even
when the fibre is empty. -/
theorem faceStar_cover {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) :
    (⋃ a ∈ (Finset.univ : Finset (FacesOver f K s)), faceStar f K b a) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    apply Set.mem_iUnion.mpr
    refine ⟨supportLabel f K b x, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Finset.Subset.refl _

/-- Every actual finite simplicial fibre has finitely generated integral
singular homology in every degree. -/
theorem finite_integral_homology {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    FiniteHomology (FaceFibre f (realization K) b) := by
  apply finiteHomology_of_good_cover Finset.univ (faceStar f K b)
    (fun a _ => faceStar_isOpen f K b a) (faceStar_cover f K b)
  intro t _ ht
  exact faceStar_intersection_good f K b t ht

/-- The finite star cover also gives an explicit upper vanishing bound. -/
theorem integral_homology_vanishingAbove {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    VanishingAbove (FaceFibre f (realization K) b) (Fintype.card (FacesOver f K s)) := by
  simpa only [Finset.card_univ] using vanishingAbove_of_good_cover
    (Finset.univ : Finset (FacesOver f K s)) (faceStar f K b)
    (fun a _ => faceStar_isOpen f K b a) (faceStar_cover f K b)
    (fun t _ ht => faceStar_intersection_good f K b t ht)

/-- The literal fibre of the continuous map on realizations has finite
integral singular homology. -/
theorem finite_mapFibre_integral_homology (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L) :
    FiniteHomology {x : realization K // simplicialMap f K L hf x = y} :=
  (finite_integral_homology f K
    (⟨y.val, rfl⟩ : FaceInterior y.val.weights.support)).of_homeomorph
      (mapFibreHomeomorph f K L hf y.property ⟨y, rfl⟩).symm

/-- The actual map fibre inherits the same finite-star degree bound. -/
theorem mapFibre_integral_homology_vanishingAbove (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L) :
    VanishingAbove {x : realization K // simplicialMap f K L hf x = y}
      (Fintype.card (FacesOver f K y.val.weights.support)) :=
  (integral_homology_vanishingAbove f K
    (⟨y.val, rfl⟩ : FaceInterior y.val.weights.support)).of_homeomorph
      (mapFibreHomeomorph f K L hf y.property ⟨y, rfl⟩).symm

/-- The target point for viewing a realization as a constant-map fibre. -/
def pointFaceInterior : FaceInterior ({()} : Finset Unit) :=
  ⟨StdSimplex.single (), by simp⟩

/-- A coefficient realization is literally the fibre of its constant map. -/
def realizationConstantFibreHomeomorph (K : PreAbstractSimplicialComplex I) :
    realization K ≃ₜ
      FaceFibre (fun _ : I => ()) (realization K) pointFaceInterior where
  toFun x := ⟨x.val, x.property, Subsingleton.elim _ _⟩
  invFun x := ⟨x.val, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- A finite coefficient realization itself has finite integral homology. -/
theorem finite_realization_integral_homology (K : PreAbstractSimplicialComplex I) :
    FiniteHomology (realization K) :=
  (finite_integral_homology (fun _ : I => ()) K pointFaceInterior).of_homeomorph
    (realizationConstantFibreHomeomorph K).symm

/-- The constant-map fibre also gives an upper degree bound for a finite
coefficient realization. -/
theorem realization_integral_homology_vanishingAbove (K : PreAbstractSimplicialComplex I) :
    VanishingAbove (realization K)
      (Fintype.card (FacesOver (fun _ : I => ()) K ({()} : Finset Unit))) :=
  (integral_homology_vanishingAbove (fun _ : I => ()) K pointFaceInterior).of_homeomorph
    (realizationConstantFibreHomeomorph K).symm

end Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve
