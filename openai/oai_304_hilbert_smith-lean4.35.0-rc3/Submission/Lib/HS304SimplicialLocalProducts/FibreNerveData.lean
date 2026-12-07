-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts.SimplexCombinations

/-!
# A finite nerve associated to a simplicial fibre

Vertices are source faces mapping onto the target face. A family of vertices
is a nerve simplex when their union is a source face. Products of barycentric
coordinates give explicit continuous coefficients on that nerve; averages of
fixed fibre points give a map back to the literal fibre.
-/

namespace Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Source faces lying over the specified target face. -/
abbrev FacesOver (f : I → J) (K : PreAbstractSimplicialComplex I) (s : Finset J) :=
  {a : Finset I // a ∈ K.faces ∧ a.image f = s}

local instance facesOverFinite (f : I → J) (K : PreAbstractSimplicialComplex I) (s : Finset J) :
    Fintype (FacesOver f K s) := Fintype.ofFinite _

/-- The union of the source faces labelling a finite family. -/
def labelUnion {f : I → J} {K : PreAbstractSimplicialComplex I} {s : Finset J}
    (t : Finset (FacesOver f K s)) : Finset I := t.biUnion Subtype.val

theorem labelUnion_mono {f : I → J} {K : PreAbstractSimplicialComplex I} {s : Finset J}
    {t u : Finset (FacesOver f K s)} (h : t ⊆ u) : labelUnion t ⊆ labelUnion u := by
  intro i hi
  obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨a, h ha, hia⟩

theorem labelUnion_nonempty {f : I → J} {K : PreAbstractSimplicialComplex I} {s : Finset J}
    {t : Finset (FacesOver f K s)} (ht : t.Nonempty) : (labelUnion t).Nonempty := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces a.property.1).1
  exact ⟨i, Finset.mem_biUnion.mpr ⟨a, ha, hi⟩⟩

/-- The actual finite abstract nerve. -/
def nerve (f : I → J) (K : PreAbstractSimplicialComplex I) (s : Finset J) :
    PreAbstractSimplicialComplex (FacesOver f K s) where
  faces := {t | t.Nonempty ∧ labelUnion t ∈ K.faces}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    intro u hut hu
    exact ⟨hu, (K.isRelLowerSet_faces ht.2).2
      (labelUnion_mono hut) (labelUnion_nonempty hu)⟩

/-- A fixed actual fibre point with each labelled coordinate nonzero. -/
def centre {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) : StdSimplex ℝ I :=
  faceReweight f
    (StdSimplex.subBarycenter a.val (K.isRelLowerSet_faces a.property.1).1)
    (by rw [map_support, support_subBarycenter]; exact a.property.2) b

@[simp]
theorem centre_support {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) :
    (centre f K b a).weights.support = a.val := by
  simp [centre, faceReweight_support, support_subBarycenter]

@[simp]
theorem centre_map {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) : (centre f K b a).map f = b.val := by
  simp [centre]

/-- An explicit weight supported on the open star of the labelled face. -/
def faceWeight {f : I → J} {K : PreAbstractSimplicialComplex I} {s : Finset J}
    (x : StdSimplex ℝ I) (a : FacesOver f K s) : ℝ := ∏ i ∈ a.val, x.weights i

theorem faceWeight_nonneg {f : I → J} {K : PreAbstractSimplicialComplex I} {s : Finset J}
    (x : StdSimplex ℝ I) (a : FacesOver f K s) : 0 ≤ faceWeight x a :=
  Finset.prod_nonneg fun i _ => x.weights_nonneg i

theorem faceWeight_ne_zero_iff {f : I → J} {K : PreAbstractSimplicialComplex I} {s : Finset J}
    (x : StdSimplex ℝ I) (a : FacesOver f K s) :
    faceWeight x a ≠ 0 ↔ a.val ⊆ x.weights.support := by
  simp only [faceWeight, Finset.prod_ne_zero_iff, Finset.subset_iff, Finsupp.mem_support_iff]

/-- The total unnormalized star weight. -/
def totalWeight {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (x : StdSimplex ℝ I) : ℝ := ∑ a : FacesOver f K s, faceWeight x a

/-- The source support itself labels a positive term of the total weight. -/
theorem totalWeight_pos {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) : 0 < totalWeight (s := s) f K x.val := by
  let a : FacesOver f K s := ⟨x.val.weights.support, x.property.1, by
    rw [← map_support, x.property.2, b.property]⟩
  have ha : faceWeight x.val a ≠ 0 :=
    (faceWeight_ne_zero_iff x.val a).mpr (Finset.Subset.refl _)
  exact lt_of_lt_of_le (lt_of_le_of_ne (faceWeight_nonneg x.val a) (Ne.symm ha))
    (Finset.single_le_sum (fun a _ => faceWeight_nonneg x.val a) (Finset.mem_univ a))

/-- Actual normalized barycentric coordinates on the finite nerve. -/
def coordinates {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) :
    StdSimplex ℝ (FacesOver f K s) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun a => faceWeight x.val a / totalWeight (s := s) f K x.val)
  nonneg a := div_nonneg (faceWeight_nonneg x.val a) (totalWeight_pos f K b x).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ a : FacesOver f K s, faceWeight x.val a / totalWeight (s := s) f K x.val) = 1
    rw [← Finset.sum_div]
    exact div_self (totalWeight_pos f K b x).ne'

@[simp]
theorem coordinates_weights {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) (a : FacesOver f K s) :
    (coordinates f K b x).weights a = faceWeight x.val a / totalWeight (s := s) f K x.val := rfl

/-- Exactly the labels contained in the source support get nonzero weight. -/
theorem coordinates_support_iff {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) (a : FacesOver f K s) :
    a ∈ (coordinates f K b x).weights.support ↔ a.val ⊆ x.val.weights.support := by
  simp only [Finsupp.mem_support_iff, coordinates_weights, ne_eq, div_eq_zero_iff,
    (totalWeight_pos f K b x).ne', or_false, faceWeight_ne_zero_iff]

/-- All labelled vertices used by the nerve map are already source vertices. -/
theorem coordinates_union_subset {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) :
    labelUnion (coordinates f K b x).weights.support ⊆ x.val.weights.support := by
  intro i hi
  obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
  exact (coordinates_support_iff f K b x a).mp ha hia

/-- The coordinates land in the actual nerve realization. -/
theorem coordinates_mem {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) :
    coordinates f K b x ∈ realization (nerve f K s) := by
  refine ⟨(coordinates f K b x).support_weights_nonempty, ?_⟩
  exact (K.isRelLowerSet_faces x.property.1).2
    (coordinates_union_subset f K b x)
    (labelUnion_nonempty (coordinates f K b x).support_weights_nonempty)

/-- The normalized coefficients vary continuously on the literal fibre. -/
theorem continuous_coordinates {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) : Continuous (coordinates f K b) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (FacesOver f K s)).continuous_iff]
  apply continuous_pi
  intro a
  have hweight (a : FacesOver f K s) :
      Continuous (fun x : FaceFibre f (realization K) b => faceWeight x.val a) :=
    continuous_finsetProd _ fun i _ =>
      (StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val
  exact (hweight a).div (continuous_finsetSum _ fun a _ => hweight a)
    (fun x => (totalWeight_pos f K b x).ne')

/-- The forward map from the actual fibre to its finite nerve. -/
def toNerve {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) : C(FaceFibre f (realization K) b, realization (nerve f K s)) where
  toFun x := ⟨coordinates f K b x, coordinates_mem f K b x⟩
  continuous_toFun := (continuous_coordinates f K b).subtype_mk _

/-- Averaging the fixed centre points uses only the union of the nerve labels. -/
theorem average_support_subset {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (z : StdSimplex ℝ (FacesOver f K s)) :
    (weightedSum z (centre f K b)).weights.support ⊆ labelUnion z.weights.support := by
  simpa only [centre_support, labelUnion] using weightedSum_support_subset z (centre f K b)

/-- The backward map from the finite nerve to the literal fibre. -/
def fromNerve {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) : C(realization (nerve f K s), FaceFibre f (realization K) b) where
  toFun z := ⟨weightedSum z.val (centre f K b),
    (K.isRelLowerSet_faces z.property.2).2 (average_support_subset f K b z.val)
      (weightedSum z.val (centre f K b)).support_weights_nonempty,
    map_weightedSum f z.val (centre f K b) b.val (centre_map f K b)⟩
  continuous_toFun :=
    (continuous_weightedSum (fun z : realization (nerve f K s) => z.val)
      continuous_subtype_val (centre f K b)).subtype_mk _

end

end Submission.Lib.HS304SimplicialLocalProducts.FibreNerve
