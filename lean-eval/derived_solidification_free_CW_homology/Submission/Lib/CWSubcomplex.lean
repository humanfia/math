import Mathlib
import ChallengeDeps
import Submission.Lib.CWCompactness
/-!
# Intrinsic CW structures on subcomplexes

A CW structure on an ambient closed subset induces a CW structure on the
subtype, with the same cells. This preserves finiteness, and combines with
compact containment to factor compact families through finite CW spaces.
-/

open Topology Set Metric Function
open scoped Classical
noncomputable section
namespace Submission.Lib.CWSubcomplex

/-- Restrict the codomain of a partial equivalence, with a prescribed fallback outside the subset. -/
def partialEquivCodRestrict {A B : Type*} (e : PartialEquiv A B) (S : Set B)
    (s : S) (he : e.target ⊆ S) : PartialEquiv A S where
  toFun a := if h : e a ∈ S then ⟨e a, h⟩ else s
  invFun b := e.symm b.val
  source := e.source
  target := Subtype.val ⁻¹' e.target
  map_source' := by
    intro a ha
    simp [he (e.map_source ha), e.map_source ha]
  map_target' := by
    intro b hb
    exact e.map_target hb
  left_inv' := by
    intro a ha
    simp [he (e.map_source ha), e.left_inv ha]
  right_inv' := by
    intro b hb
    apply Subtype.ext
    simp [e.right_inv hb, Subtype.property]

lemma partialEquivCodRestrict_coe {A B : Type*} (e : PartialEquiv A B) (S : Set B)
    (s : S) (he : e.target ⊆ S) {a : A} (ha : e a ∈ S) :
    ((partialEquivCodRestrict e S s he a : S) : B) = e a := by
  simp [partialEquivCodRestrict, ha]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- The characteristic map of a cell with codomain restricted to its CW complex. -/
def intrinsicCellMap (n : ℕ) (i : RelCWComplex.cell C n) : PartialEquiv (Fin n → ℝ) C :=
  partialEquivCodRestrict (RelCWComplex.map n i) C
    ⟨RelCWComplex.map n i 0, CWComplex.openCell_subset_complex n i ⟨0, by simp, rfl⟩⟩ (by
      intro x hx
      apply CWComplex.openCell_subset_complex n i
      refine ⟨(RelCWComplex.map n i).symm x, ?_, (RelCWComplex.map n i).right_inv hx⟩
      simpa only [RelCWComplex.source_eq] using (RelCWComplex.map n i).map_target hx)


omit [T2Space X] in
lemma intrinsicCellMap_coe (n : ℕ) (i : RelCWComplex.cell C n)
    {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    ((intrinsicCellMap n i x : C) : X) = RelCWComplex.map n i x := by
  apply partialEquivCodRestrict_coe
  exact CWComplex.closedCell_subset_complex n i ⟨x, hx, rfl⟩

omit [T2Space X] in
lemma intrinsicCellMap_image (n : ℕ) (i : RelCWComplex.cell C n)
    (A : Set (Fin n → ℝ)) (hA : A ⊆ closedBall 0 1) :
    intrinsicCellMap n i '' A = Subtype.val ⁻¹' (RelCWComplex.map n i '' A) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (intrinsicCellMap_coe n i (hA hx)).symm⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, Subtype.ext ?_⟩
    exact (intrinsicCellMap_coe n i (hA hx)).trans hxy

/-- A CW structure on a closed subset, now viewed on the subtype itself. -/
abbrev intrinsicCWComplex : CWComplex (univ : Set C) where
  cell n := RelCWComplex.cell C n
  map := intrinsicCellMap
  source_eq n i := RelCWComplex.source_eq n i
  continuousOn n i := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (RelCWComplex.continuousOn n i).congr (fun x hx => intrinsicCellMap_coe n i hx)
  continuousOn_symm n i :=
    (RelCWComplex.continuousOn_symm n i).comp continuous_subtype_val.continuousOn (fun _ h => h)
  pairwiseDisjoint' := by
    intro a ha b hb hab
    change Disjoint (intrinsicCellMap a.1 a.2 '' ball 0 1)
      (intrinsicCellMap b.1 b.2 '' ball 0 1)
    rw [intrinsicCellMap_image _ _ _ ball_subset_closedBall,
      intrinsicCellMap_image _ _ _ ball_subset_closedBall]
    exact (CWComplex.disjoint_openCell_of_ne hab).preimage Subtype.val
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := CWComplex.mapsTo n i
    rw [mapsTo_iff_image_subset] at hI
    refine ⟨I, ?_⟩
    rw [mapsTo_iff_image_subset, intrinsicCellMap_image _ _ _ sphere_subset_closedBall]
    intro x hx
    obtain ⟨m, hm, j, hj, hxj⟩ := by
      simpa only [mem_iUnion, exists_prop] using hI hx
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr ⟨j,
      mem_iUnion.mpr ⟨hj, by rwa [intrinsicCellMap_image _ _ _ subset_rfl]⟩⟩⟩⟩
  closed' A hA h := by
    have hi : IsClosed (Subtype.val '' A : Set X) := by
      apply (CWComplex.closed C _ (image_subset_iff.mpr (fun x hx => x.property))).mpr
      intro n i
      have heq : Subtype.val '' (A ∩ intrinsicCellMap n i '' closedBall 0 1) =
          (Subtype.val '' A) ∩ CWComplex.closedCell n i := by
        rw [intrinsicCellMap_image _ _ _ subset_rfl]
        exact Set.image_inter_preimage Subtype.val A (CWComplex.closedCell n i)
      rw [← heq]
      have he : IsClosedEmbedding (Subtype.val : C → X) :=
        IsClosedEmbedding.subtypeVal (CWComplex.isClosed (C := C))
      exact he.isClosedMap _ (h n i)
    have heq : Subtype.val ⁻¹' (Subtype.val '' A) = A :=
      Set.preimage_image_eq A Subtype.val_injective
    rw [← heq]
    exact hi.preimage continuous_subtype_val
  union' := by
    ext x
    simp only [intrinsicCellMap_image _ _ _ subset_rfl, mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hx := (CWComplex.union (C := C)).symm.subset x.property
    simpa only [CWComplex.closedCell, mem_iUnion] using hx

/-- Passing from an ambient closed subset to its subtype preserves finiteness of the CW structure. -/
lemma intrinsicCWComplex_finite [CWComplex.Finite C] :
    letI := intrinsicCWComplex (C := C)
    CWComplex.Finite (univ : Set C) := by
  let := intrinsicCWComplex (C := C)
  apply CWComplex.finite_of_finite_cells
  exact CWComplex.finite_cells_of_finite (C := C)

/-- A compact family of points in a CW complex factors continuously through a finite subcomplex. -/
theorem continuousMap_factors_finite_subcomplex {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y, X)) (hf : Set.range f ⊆ C) :
    ∃ (E : CWComplex.Subcomplex C), CWComplex.Finite (E : Set X) ∧
      ∃ g : C(Y, (E : Set X)), ∀ y, (g y : X) = f y := by
  obtain ⟨E, hE, hfE⟩ :=
    Submission.Lib.CWCompactness.exists_finite_subcomplex_containing_compact
      (isCompact_range f.continuous) hf
  refine ⟨E, hE, ⟨fun y => ⟨f y, hfE ⟨y, rfl⟩⟩, f.continuous.subtype_mk _⟩, ?_⟩
  intro y
  rfl

/-- The containing finite subcomplex can also be viewed as an intrinsic finite CW space. -/
theorem continuousMap_factors_finite_CW {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y, X)) (hf : Set.range f ⊆ C) :
    ∃ (E : CWComplex.Subcomplex C),
      ∃ (c : CWComplex (univ : Set (E : Set X))),
      letI := c
      CWComplex.Finite (univ : Set (E : Set X)) ∧
      ∃ g : C(Y, (E : Set X)), ∀ y, (g y : X) = f y := by
  obtain ⟨E, hE, g, hg⟩ := continuousMap_factors_finite_subcomplex f hf
  have := hE
  exact ⟨E, intrinsicCWComplex, intrinsicCWComplex_finite, g, hg⟩

end Submission.Lib.CWSubcomplex
