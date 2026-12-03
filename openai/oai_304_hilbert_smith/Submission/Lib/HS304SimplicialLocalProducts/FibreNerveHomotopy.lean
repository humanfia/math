-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts.FibreNerveData
import Mathlib.Topology.Homotopy.Equiv

/-!
# A simplicial fibre has finite-polyhedral homotopy type

The two explicit nerve maps are homotopy inverses. Their straight-line
homotopies stay in one source face, respectively in one nerve face, by the
support bounds proved for their barycentric formulas.
-/

namespace Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local instance (f : I → J) (K : PreAbstractSimplicialComplex I) (s : Finset J) :
    Fintype (FacesOver f K s) := facesOverFinite f K s

/-- Returning from the nerve introduces no source vertex. -/
theorem from_to_support_subset {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) :
    (fromNerve f K b (toNerve f K b x)).val.weights.support ⊆ x.val.weights.support :=
  (average_support_subset f K b (coordinates f K b x)).trans (coordinates_union_subset f K b x)

/-- The converse composite uses only labels contained in the old label union. -/
theorem to_from_union_subset {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (z : realization (nerve f K s)) :
    labelUnion (toNerve f K b (fromNerve f K b z)).val.weights.support ⊆
      labelUnion z.val.weights.support :=
  (coordinates_union_subset f K b (fromNerve f K b z)).trans
    (average_support_subset f K b z.val)

/-- Interpolating from a supported fibre point to the original point stays
in the original source face. -/
theorem blend_fibre_mem {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x y : FaceFibre f (realization K) b)
    (hy : y.val.weights.support ⊆ x.val.weights.support) (t : unitInterval) :
    blend y.val x.val t (unitInterval.nonneg t) (unitInterval.le_one t) ∈ realization K := by
  apply (K.isRelLowerSet_faces x.property.1).2
  · exact (blend_support_subset y.val x.val t _ _).trans
      (Finset.union_subset hy (Finset.Subset.refl _))
  · exact (blend y.val x.val t _ _).support_weights_nonempty

/-- The first explicit homotopy, from the fibre composite to its identity. -/
def leftHomotopy {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) :
    ContinuousMap.Homotopy ((fromNerve f K b).comp (toNerve f K b))
      (ContinuousMap.id (FaceFibre f (realization K) b)) where
  toFun u :=
    ⟨blend (fromNerve f K b (toNerve f K b u.2)).val u.2.val u.1
      (unitInterval.nonneg u.1) (unitInterval.le_one u.1),
      blend_fibre_mem f K b u.2 (fromNerve f K b (toNerve f K b u.2))
        (from_to_support_subset f K b u.2) u.1,
      map_blend f _ _ b.val (fromNerve f K b (toNerve f K b u.2)).property.2
        u.2.property.2 u.1 _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_blend
      (fun u : unitInterval × FaceFibre f (realization K) b =>
        (fromNerve f K b (toNerve f K b u.2)).val)
      (fun u => u.2.val)
      (continuous_subtype_val.comp
        ((fromNerve f K b).continuous.comp ((toNerve f K b).continuous.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) (fun u => u.1) continuous_fst
  map_zero_left x := by apply Subtype.ext; exact blend_zero _ _ (by norm_num) (by norm_num)
  map_one_left x := by apply Subtype.ext; exact blend_one _ _ (by norm_num) (by norm_num)

/-- The support condition for straight interpolation on the finite nerve. -/
theorem blend_nerve_mem {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (z w : realization (nerve f K s))
    (hw : labelUnion w.val.weights.support ⊆ labelUnion z.val.weights.support)
    (t : unitInterval) :
    blend w.val z.val t (unitInterval.nonneg t) (unitInterval.le_one t) ∈
      realization (nerve f K s) := by
  let q := blend w.val z.val t (unitInterval.nonneg t) (unitInterval.le_one t)
  have hq : labelUnion q.weights.support ⊆ labelUnion z.val.weights.support := by
    intro i hi
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    have ha' := blend_support_subset w.val z.val t (unitInterval.nonneg t)
      (unitInterval.le_one t) ha
    rcases Finset.mem_union.mp ha' with ha' | ha'
    · exact hw (Finset.mem_biUnion.mpr ⟨a, ha', hia⟩)
    · exact Finset.mem_biUnion.mpr ⟨a, ha', hia⟩
  exact ⟨q.support_weights_nonempty, (K.isRelLowerSet_faces z.property.2).2 hq
    (labelUnion_nonempty q.support_weights_nonempty)⟩

/-- The second explicit homotopy, from the nerve composite to its identity. -/
def rightHomotopy {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) :
    ContinuousMap.Homotopy ((toNerve f K b).comp (fromNerve f K b))
      (ContinuousMap.id (realization (nerve f K s))) where
  toFun u :=
    ⟨blend (toNerve f K b (fromNerve f K b u.2)).val u.2.val u.1
      (unitInterval.nonneg u.1) (unitInterval.le_one u.1),
      blend_nerve_mem f K u.2 (toNerve f K b (fromNerve f K b u.2))
        (to_from_union_subset f K b u.2) u.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_blend
      (fun u : unitInterval × realization (nerve f K s) =>
        (toNerve f K b (fromNerve f K b u.2)).val)
      (fun u => u.2.val)
      (continuous_subtype_val.comp
        ((toNerve f K b).continuous.comp ((fromNerve f K b).continuous.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) (fun u => u.1) continuous_fst
  map_zero_left x := by apply Subtype.ext; exact blend_zero _ _ (by norm_num) (by norm_num)
  map_one_left x := by apply Subtype.ext; exact blend_one _ _ (by norm_num) (by norm_num)

/-- Every literal fibre is homotopy equivalent to the realization of its
explicit finite abstract simplicial nerve. -/
def homotopyEquiv {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) :
    ContinuousMap.HomotopyEquiv (FaceFibre f (realization K) b) (realization (nerve f K s)) where
  toFun := toNerve f K b
  invFun := fromNerve f K b
  left_inv := ⟨leftHomotopy f K b⟩
  right_inv := ⟨rightHomotopy f K b⟩

end

end Submission.Lib.HS304SimplicialLocalProducts.FibreNerve
