-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts.Faces
import Submission.Lib.HS304SimplicialLocalProducts.Regular

/-!
# Dense-open local products for finite simplicial maps

A map of finite abstract simplicial complexes has actual product charts on the
dense open union of maximal target face interiors. The charts use the actual
fibre and commute with the map, rather than merely identifying fibre types.
-/

namespace Submission.Lib.HS304SimplicialLocalProducts

open Convexity

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- The continuous map on actual realizations induced by a face-preserving
map of vertices. -/
def simplicialMap (f : I → J) (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) : C(realization K, realization L) where
  toFun x := ⟨x.val.map f, map_mem_realization f K L hf x.property⟩
  continuous_toFun := ((StdSimplex.continuous_map ℝ f).comp continuous_subtype_val).subtype_mk _

/-- An individual open simplex, as a subset of the actual realization. -/
def faceStratum (L : PreAbstractSimplicialComplex J) (s : Finset J) : Set (realization L) :=
  {y | y.val.weights.support = s}

omit [Fintype J] [DecidableEq J] in
/-- The interior of a maximal face is open in the whole complex. -/
theorem isOpen_faceStratum (L : PreAbstractSimplicialComplex J) {s : Finset J}
    (hs : Maximal (fun s => s ∈ L.faces) s) : IsOpen (faceStratum L s) := by
  classical
  have heq : faceStratum L s = ⋂ j ∈ s, {y : realization L | 0 < y.val.weights j} := by
    ext y
    simp only [faceStratum, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hy j hj
      exact lt_of_le_of_ne (y.val.weights_nonneg j)
        (Ne.symm (Finsupp.mem_support_iff.mp (hy.symm ▸ hj)))
    · intro hy
      have hsy : s ⊆ y.val.weights.support := fun j hj =>
        Finsupp.mem_support_iff.mpr (hy j hj).ne'
      exact (hs.eq_of_le y.property hsy).symm
  rw [heq]
  exact isOpen_biInter_finset fun j _ => isOpen_lt continuous_const
    ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_subtype_val)

/-- Its intrinsic coordinates are precisely those of the target face. -/
def faceStratumHomeomorph (L : PreAbstractSimplicialComplex J) {s : Finset J}
    (hs : s ∈ L.faces) : faceStratum L s ≃ₜ FaceInterior s where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, by change y.val.weights.support ∈ L.faces; rw [y.property]; exact hs⟩,
    y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- The actual inverse image of a target stratum, with its subtype topology. -/
def stratumPreimageHomeomorph (f : I → J) (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J) (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    (s : Finset J) :
    {x : realization K // simplicialMap f K L hf x ∈ faceStratum L s} ≃ₜ
      FacePreimage f (realization K) s where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- The fibre in realization coordinates is the literal fibre of the
continuous simplicial map. -/
def mapFibreHomeomorph (f : I → J) (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J) (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    {s : Finset J} (hs : s ∈ L.faces) (b : faceStratum L s) :
    {x : realization K // simplicialMap f K L hf x = b.val} ≃ₜ
      FaceFibre f (realization K) (faceStratumHomeomorph L hs b) where
  toFun x := ⟨x.val.val, x.val.property, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, Subtype.ext x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- Product coordinates over each target-face interior. -/
def mapFaceProduct (f : I → J) (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J) (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    {s : Finset J} (hs : s ∈ L.faces) (b : faceStratum L s) :
    {x : realization K // simplicialMap f K L hf x ∈ faceStratum L s} ≃ₜ
      {x : realization K // simplicialMap f K L hf x = b.val} × faceStratum L s :=
  (stratumPreimageHomeomorph f K L hf s).trans
    ((complexFaceTrivialization f K (faceStratumHomeomorph L hs b)).trans
      ((mapFibreHomeomorph f K L hf hs b).symm.prodCongr (faceStratumHomeomorph L hs).symm))

@[simp]
theorem mapFaceProduct_snd (f : I → J) (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J) (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    {s : Finset J} (hs : s ∈ L.faces) (b : faceStratum L s)
    (x : {x : realization K // simplicialMap f K L hf x ∈ faceStratum L s}) :
    (mapFaceProduct f K L hf hs b x).2.val = simplicialMap f K L hf x.val := rfl

/-- The fibres of the actual continuous simplicial map are compact. -/
theorem compactSpace_mapFibre (f : I → J) (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J) (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    (b : realization L) : CompactSpace {x : realization K // simplicialMap f K L hf x = b} := by
  letI : CompactSpace (realization K) :=
    isCompact_iff_compactSpace.mp (isClosed_realization K).isCompact
  letI : T2Space (StdSimplex ℝ J) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).t2Space
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (simplicialMap f K L hf).continuous continuous_const).isCompact

/-- Over the dense open union of facet interiors every finite simplicial
map is locally an actual product projection. -/
theorem exists_localProduct_over_regular (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    (y : realization L) (hy : y ∈ regular L) :
    ∃ U : Set (realization L), IsOpen U ∧ y ∈ U ∧
      ∃ e : {x : realization K // simplicialMap f K L hf x ∈ U} ≃ₜ
        {x : realization K // simplicialMap f K L hf x = y} × U,
        ∀ x, (e x).2.val = simplicialMap f K L hf x.val := by
  refine ⟨faceStratum L y.val.weights.support, isOpen_faceStratum L hy, rfl,
    mapFaceProduct f K L hf y.property ⟨y, rfl⟩, ?_⟩
  intro x
  rfl

end

end Submission.Lib.HS304SimplicialLocalProducts
