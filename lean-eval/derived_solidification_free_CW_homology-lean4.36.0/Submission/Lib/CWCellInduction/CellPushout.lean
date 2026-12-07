-- Adapted from: here:o003
-- Adapted from this LOT tree, o003, session x0032, commit 8e14f3d.
-- Source: Submission/Obl/dsol_m_cw_comparison/CellPushout.lean.
import Submission.Lib.CWCellInduction.CellGeometry

noncomputable section

open Topology TopologicalSpace Set Metric CategoryTheory CategoryTheory.Limits
open Submission.Lib.CellAttachment

namespace Submission.Lib.CWCellInduction

section QuotientDesc

variable {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
  {q : A → B} (hq : IsQuotientMap q) (g : C(A, Z))
  (hg : ∀ x y, q x = q y → g x = g y)

/-- Descend a continuous function constant on the fibers of a quotient map. -/
def quotientDesc : C(B, Z) where
  toFun b := g (hq.surjective b).choose
  continuous_toFun := hq.continuous_iff.mpr (by
    apply g.continuous.congr
    intro a
    exact hg a _ (hq.surjective (q a)).choose_spec.symm)

lemma quotientDesc_comp (a : A) : quotientDesc hq g hg (q a) = g a :=
  hg _ a (hq.surjective (q a)).choose_spec

end QuotientDesc

variable {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  (a : CellIndex C) (ha : ∀ b : CellIndex C, b.1 ≤ a.1)

def cellCharacteristic : disk a.1 ⟶ TopCat.of C :=
  TopCat.ofHom ⟨fun x => ⟨RelCWComplex.map a.1 a.2 x,
    CWComplex.closedCell_subset_complex (C := C) a.1 a.2 ⟨x, x.property, rfl⟩⟩,
    (RelCWComplex.continuousOn a.1 a.2).domRestrict.subtype_mk _⟩

def cellAttaching : boundary a.1 ⟶ TopCat.of (otherCells a) :=
  TopCat.ofHom ⟨fun x => ⟨RelCWComplex.map a.1 a.2 x,
    frontier_subset_other_cells a ha a ⟨x, x.property, rfl⟩⟩,
    ((RelCWComplex.continuousOn a.1 a.2).mono sphere_subset_closedBall).domRestrict.subtype_mk _⟩

def cellBaseInclusion : TopCat.of (otherCells a) ⟶ TopCat.of C :=
  TopCat.ofHom ⟨fun x => ⟨x.1, (removeTopCell a ha).subset_complex x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

lemma cellAttachment_comm :
    cellAttaching a ha ≫ cellBaseInclusion a ha =
      boundaryInclusion a.1 ≫ cellCharacteristic a := by
  ext x
  rfl

include ha in
lemma characteristic_mem_base_iff (x : disk a.1) :
    RelCWComplex.map a.1 a.2 x ∈ otherCells a ↔ (x.1 : Fin a.1 → ℝ) ∈ sphere 0 1 := by
  constructor
  · intro hx
    rw [← closedBall_sdiff_ball]
    refine ⟨x.2, ?_⟩
    intro hball
    exact (otherCells_disjoint a).notMem_of_mem_left hx ⟨x.1, hball, rfl⟩
  · intro hx
    exact frontier_subset_other_cells a ha a ⟨x.1, hx, rfl⟩

def attachmentPresentation : C(otherCells a ⊕ disk a.1, C) where
  toFun := Sum.elim (cellBaseInclusion a ha) (cellCharacteristic a)
  continuous_toFun := (cellBaseInclusion a ha).hom.continuous.sumElim
    (cellCharacteristic a).hom.continuous

lemma attachmentPresentation_surjective :
    Function.Surjective (attachmentPresentation a ha) := by
  intro x
  have hx := (otherCells_union_closedCell a).symm.subset x.2
  rcases hx with hx | ⟨y, hy, hxy⟩
  · exact ⟨Sum.inl ⟨x.1, hx⟩, rfl⟩
  · exact ⟨Sum.inr ⟨y, hy⟩, Subtype.ext hxy⟩

include ha in
lemma otherCells_compact [CWComplex.Finite C] : CompactSpace (otherCells a) := by
  letI : CWComplex (otherCells a) := inferInstanceAs (CWComplex (removeTopCell a ha : Set X))
  letI : CWComplex.Finite (otherCells a) :=
    inferInstanceAs (CWComplex.Finite (removeTopCell a ha : Set X))
  exact finiteCW_compact

include ha in
lemma otherCells_metrizable [CWComplex.Finite C] : MetrizableSpace (otherCells a) := by
  letI : CWComplex (otherCells a) := inferInstanceAs (CWComplex (removeTopCell a ha : Set X))
  letI : CWComplex.Finite (otherCells a) :=
    inferInstanceAs (CWComplex.Finite (removeTopCell a ha : Set X))
  exact finiteCW_metrizable

lemma attachmentPresentation_quotient [CWComplex.Finite C] :
    IsQuotientMap (attachmentPresentation a ha) := by
  letI := otherCells_compact a ha
  exact (attachmentPresentation a ha).continuous.isClosedMap.isQuotientMap
    (attachmentPresentation a ha).continuous (attachmentPresentation_surjective a ha)

section Desc

variable (s : PushoutCocone (cellAttaching a ha) (boundaryInclusion a.1))

def attachmentCoconeMap : C(otherCells a ⊕ disk a.1, s.pt) where
  toFun := Sum.elim s.inl s.inr
  continuous_toFun := s.inl.hom.continuous.sumElim s.inr.hom.continuous

lemma attachmentCoconeMap_cross (x : otherCells a) (y : disk a.1)
    (h : (cellBaseInclusion a ha) x = cellCharacteristic a y) : s.inl x = s.inr y := by
  have hxy : x.1 = RelCWComplex.map a.1 a.2 y := congrArg Subtype.val h
  have hy : (y.1 : Fin a.1 → ℝ) ∈ sphere 0 1 :=
    (characteristic_mem_base_iff a ha y).mp (hxy ▸ x.2)
  have hw := ConcreteCategory.congr_hom s.condition ⟨y.1, hy⟩
  change s.inl (cellAttaching a ha ⟨y.1, hy⟩) = s.inr y at hw
  convert hw using 1
  congr 1
  exact Subtype.ext hxy

lemma attachmentCoconeMap_fibers :
    ∀ x y, attachmentPresentation a ha x = attachmentPresentation a ha y →
      attachmentCoconeMap a ha s x = attachmentCoconeMap a ha s y := by
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h : x = y := Subtype.ext (congrArg (fun z : C => z.1) hxy)
      exact congrArg (fun z => s.inl z) h
    | inr y => exact attachmentCoconeMap_cross a ha s x y hxy
  | inr x =>
    cases y with
    | inl y => exact (attachmentCoconeMap_cross a ha s y x hxy.symm).symm
    | inr y =>
      have h : RelCWComplex.map a.1 a.2 x = RelCWComplex.map a.1 a.2 y :=
        congrArg Subtype.val hxy
      by_cases hx : RelCWComplex.map a.1 a.2 x ∈ otherCells a
      · let z : otherCells a := ⟨RelCWComplex.map a.1 a.2 x, hx⟩
        exact (attachmentCoconeMap_cross a ha s z x rfl).symm.trans
          (attachmentCoconeMap_cross a ha s z y (Subtype.ext h))
      · have hxb : x.1 ∈ ball (0 : Fin a.1 → ℝ) 1 := by
          rw [← closedBall_sdiff_sphere]
          exact ⟨x.2, fun hxs => hx ((characteristic_mem_base_iff a ha x).mpr hxs)⟩
        have hyb : y.1 ∈ ball (0 : Fin a.1 → ℝ) 1 := by
          rw [← closedBall_sdiff_sphere]
          exact ⟨y.2, fun hys => hx (h.symm ▸ (characteristic_mem_base_iff a ha y).mpr hys)⟩
        have he : x = y := Subtype.ext ((RelCWComplex.map a.1 a.2).injOn
          (by rwa [RelCWComplex.source_eq]) (by rwa [RelCWComplex.source_eq]) h)
        exact congrArg (fun z => s.inr z) he

end Desc

/-- A finite CW complex is obtained by attaching any cell of greatest dimension
to its complementary subcomplex. -/
theorem cellAttachment_isPushout [CWComplex.Finite C] :
    IsPushout (cellAttaching a ha) (boundaryInclusion a.1)
      (cellBaseInclusion a ha) (cellCharacteristic a) where
  w := cellAttachment_comm a ha
  isColimit' := ⟨PushoutCocone.isColimitAux'
    (PushoutCocone.mk _ _ (cellAttachment_comm a ha)) (fun s => by
      let d := quotientDesc (attachmentPresentation_quotient a ha)
        (attachmentCoconeMap a ha s) (attachmentCoconeMap_fibers a ha s)
      refine ⟨TopCat.ofHom d, ?_, ?_, ?_⟩
      · ext x
        exact quotientDesc_comp (attachmentPresentation_quotient a ha)
          (attachmentCoconeMap a ha s) (attachmentCoconeMap_fibers a ha s) (Sum.inl x)
      · ext x
        exact quotientDesc_comp (attachmentPresentation_quotient a ha)
          (attachmentCoconeMap a ha s) (attachmentCoconeMap_fibers a ha s) (Sum.inr x)
      · intro m hm₁ hm₂
        ext x
        obtain ⟨y, rfl⟩ := attachmentPresentation_surjective a ha x
        change m (attachmentPresentation a ha y) = d (attachmentPresentation a ha y)
        rw [show d (attachmentPresentation a ha y) = attachmentCoconeMap a ha s y from
          quotientDesc_comp (attachmentPresentation_quotient a ha)
            (attachmentCoconeMap a ha s) (attachmentCoconeMap_fibers a ha s) y]
        cases y with
        | inl y => exact ConcreteCategory.congr_hom hm₁ y
        | inr y => exact ConcreteCategory.congr_hom hm₂ y)⟩

def cellAttachmentSquare [CWComplex.Finite C] : Square where
  dim := a.1
  base := TopCat.of (otherCells a)
  space := TopCat.of C
  compact_base := otherCells_compact a ha
  t2_base := inferInstance
  metrizable_base := otherCells_metrizable a ha
  compact_space := finiteCW_compact
  t2_space := inferInstance
  metrizable_space := finiteCW_metrizable
  attaching := cellAttaching a ha
  inclusion := cellBaseInclusion a ha
  characteristic := cellCharacteristic a
  isPushout := cellAttachment_isPushout a ha

end Submission.Lib.CWCellInduction
