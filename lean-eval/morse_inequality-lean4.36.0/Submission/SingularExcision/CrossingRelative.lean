import Submission.SingularExcision.StandardPushoutRelative
import Submission.SingularExcision.CriticalCells

namespace Submission
namespace SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Submission.RelativeSingular
open LeanEval.Geometry.MorseInequalities
open MorseAttachment MorseFiltration MorseFlow MorseHandle MorseModel MorseFiniteModel
open scoped Topology ContinuousMap Manifold ContDiff

namespace CriticalCells

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}

open SimultaneousLocalAttachments

abbrev criticalCellDimension
    (_family : SimultaneousLocalAttachments I f data c)
    (_x : CriticalFiber I f data c) : ℕ :=
  morseIndex I f _x.1

noncomputable def criticalCellFamilyHomeomorphStandard
    (family : SimultaneousLocalAttachments I f data c) :
    family.CellSpace ≃ₜ
      StandardAttachment.CellSpace (criticalCellDimension family) where
  toFun z := ⟨z.1, criticalCellHomeomorphStandardDisk family z.1 z.2⟩
  invFun z := ⟨z.1, (criticalCellHomeomorphStandardDisk family z.1).symm z.2⟩
  left_inv z := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      exact (criticalCellHomeomorphStandardDisk family z.1).symm_apply_apply z.2
  right_inv z := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      exact (criticalCellHomeomorphStandardDisk family z.1).apply_symm_apply z.2
  continuous_toFun := by
    apply continuous_sigma
    intro x
    exact continuous_sigmaMk.comp (criticalCellHomeomorphStandardDisk family x).continuous
  continuous_invFun := by
    apply continuous_sigma
    intro x
    exact continuous_sigmaMk.comp
      (criticalCellHomeomorphStandardDisk family x).symm.continuous

noncomputable def criticalCellBoundaryFamilyHomeomorphStandard
    (family : SimultaneousLocalAttachments I f data c) :
    family.CellBoundarySpace ≃ₜ
      StandardAttachment.BoundarySpace (criticalCellDimension family) where
  toFun z := ⟨z.1, criticalCellBoundaryHomeomorphStandardSphere family z.1 z.2⟩
  invFun z := ⟨z.1,
    (criticalCellBoundaryHomeomorphStandardSphere family z.1).symm z.2⟩
  left_inv z := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      exact (criticalCellBoundaryHomeomorphStandardSphere family z.1).symm_apply_apply z.2
  right_inv z := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      exact (criticalCellBoundaryHomeomorphStandardSphere family z.1).apply_symm_apply z.2
  continuous_toFun := by
    apply continuous_sigma
    intro x
    exact continuous_sigmaMk.comp
      (criticalCellBoundaryHomeomorphStandardSphere family x).continuous
  continuous_invFun := by
    apply continuous_sigma
    intro x
    exact continuous_sigmaMk.comp
      (criticalCellBoundaryHomeomorphStandardSphere family x).symm.continuous

theorem criticalCellFamilyHomeomorph_boundary_commutes
    (family : SimultaneousLocalAttachments I f data c)
    (z : family.CellBoundarySpace) :
    criticalCellFamilyHomeomorphStandard family (family.boundaryToCells z) =
      StandardAttachment.boundaryToCells (criticalCellDimension family)
        (criticalCellBoundaryFamilyHomeomorphStandard family z) := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    exact criticalCellHomeomorph_boundary_commutes family z.1 z.2

theorem boundaryToCells_isClosedEmbedding
    (family : SimultaneousLocalAttachments I f data c) :
    Topology.IsClosedEmbedding family.boundaryToCells := by
  let eBoundary := criticalCellBoundaryFamilyHomeomorphStandard family
  let eCell := criticalCellFamilyHomeomorphStandard family
  have hfactor : family.boundaryToCells =
      eCell.symm ∘ StandardAttachment.boundaryToCells
        (criticalCellDimension family) ∘ eBoundary := by
    funext z
    change family.boundaryToCells z = eCell.symm
      (StandardAttachment.boundaryToCells (criticalCellDimension family) (eBoundary z))
    apply eCell.injective
    rw [eCell.apply_symm_apply]
    exact criticalCellFamilyHomeomorph_boundary_commutes family z
  rw [hfactor]
  exact eCell.symm.isClosedEmbedding.comp
    ((StandardAttachment.boundaryToCells_isClosedEmbedding
      (criticalCellDimension family)).comp eBoundary.isClosedEmbedding)

noncomputable def standardAttachingMap
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    C(StandardAttachment.BoundarySpace (criticalCellDimension family), A) :=
  attachingMap.comp (criticalCellBoundaryFamilyHomeomorphStandard family).symm

noncomputable def criticalCellsToStandardPushout
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    C(family.CellSpace,
      StandardAttachment.Pushout (criticalCellDimension family)
        (standardAttachingMap family attachingMap)) :=
  (attachmentCellCoprojection
    (standardAttachingMap family attachingMap)
    (StandardAttachment.boundaryToCells (criticalCellDimension family))).comp
      ⟨criticalCellFamilyHomeomorphStandard family,
        (criticalCellFamilyHomeomorphStandard family).continuous⟩

theorem criticalCellPushoutToStandard_condition
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    TopCat.ofHom attachingMap ≫ TopCat.ofHom (attachmentBaseCoprojection
        (standardAttachingMap family attachingMap)
        (StandardAttachment.boundaryToCells (criticalCellDimension family))) =
      TopCat.ofHom family.boundaryToCells ≫
        TopCat.ofHom (criticalCellsToStandardPushout family attachingMap) := by
  ext z
  change attachmentBaseCoprojection
      (standardAttachingMap family attachingMap)
      (StandardAttachment.boundaryToCells (criticalCellDimension family))
      (attachingMap z) =
    attachmentCellCoprojection
      (standardAttachingMap family attachingMap)
      (StandardAttachment.boundaryToCells (criticalCellDimension family))
      (criticalCellFamilyHomeomorphStandard family (family.boundaryToCells z))
  rw [criticalCellFamilyHomeomorph_boundary_commutes]
  have ha : standardAttachingMap family attachingMap
      (criticalCellBoundaryFamilyHomeomorphStandard family z) = attachingMap z := by
    exact congrArg attachingMap
      ((criticalCellBoundaryFamilyHomeomorphStandard family).symm_apply_apply z)
  rw [← ha]
  exact ConcreteCategory.congr_hom
    (pushout.condition
      (f := TopCat.ofHom (standardAttachingMap family attachingMap))
      (g := TopCat.ofHom (StandardAttachment.boundaryToCells
        (criticalCellDimension family))))
      (criticalCellBoundaryFamilyHomeomorphStandard family z)

noncomputable def criticalCellPushoutToStandard
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    AttachmentPushout attachingMap family.boundaryToCells ⟶
      StandardAttachment.Pushout (criticalCellDimension family)
        (standardAttachingMap family attachingMap) :=
  pushout.desc
    (TopCat.ofHom (attachmentBaseCoprojection
      (standardAttachingMap family attachingMap)
      (StandardAttachment.boundaryToCells (criticalCellDimension family))))
    (TopCat.ofHom (criticalCellsToStandardPushout family attachingMap))
      (criticalCellPushoutToStandard_condition family attachingMap)

noncomputable def standardCellsToCriticalPushout
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    C(StandardAttachment.CellSpace (criticalCellDimension family),
      AttachmentPushout attachingMap family.boundaryToCells) :=
  (attachmentCellCoprojection attachingMap family.boundaryToCells).comp
    ⟨(criticalCellFamilyHomeomorphStandard family).symm,
      (criticalCellFamilyHomeomorphStandard family).symm.continuous⟩

theorem standardPushoutToCriticalCells_condition
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    TopCat.ofHom (standardAttachingMap family attachingMap) ≫
        TopCat.ofHom (attachmentBaseCoprojection attachingMap family.boundaryToCells) =
      TopCat.ofHom (StandardAttachment.boundaryToCells (criticalCellDimension family)) ≫
        TopCat.ofHom (standardCellsToCriticalPushout family attachingMap) := by
  ext z
  let w := (criticalCellBoundaryFamilyHomeomorphStandard family).symm z
  change attachmentBaseCoprojection attachingMap family.boundaryToCells
      (attachingMap w) =
    attachmentCellCoprojection attachingMap family.boundaryToCells
      ((criticalCellFamilyHomeomorphStandard family).symm
        (StandardAttachment.boundaryToCells (criticalCellDimension family) z))
  have hcell : (criticalCellFamilyHomeomorphStandard family).symm
      (StandardAttachment.boundaryToCells (criticalCellDimension family) z) =
      family.boundaryToCells w := by
    apply (criticalCellFamilyHomeomorphStandard family).injective
    rw [(criticalCellFamilyHomeomorphStandard family).apply_symm_apply]
    rw [criticalCellFamilyHomeomorph_boundary_commutes]
    exact congrArg (StandardAttachment.boundaryToCells
      (criticalCellDimension family))
      ((criticalCellBoundaryFamilyHomeomorphStandard family).apply_symm_apply z).symm
  rw [hcell]
  exact ConcreteCategory.congr_hom
    (pushout.condition (f := TopCat.ofHom attachingMap)
      (g := TopCat.ofHom family.boundaryToCells)) w

noncomputable def standardPushoutToCriticalCells
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    StandardAttachment.Pushout (criticalCellDimension family)
        (standardAttachingMap family attachingMap) ⟶
      AttachmentPushout attachingMap family.boundaryToCells :=
  pushout.desc
    (TopCat.ofHom (attachmentBaseCoprojection attachingMap family.boundaryToCells))
    (TopCat.ofHom (standardCellsToCriticalPushout family attachingMap))
      (standardPushoutToCriticalCells_condition family attachingMap)

@[simp]
theorem criticalCellPushoutToStandard_base
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) (x : A) :
    criticalCellPushoutToStandard family attachingMap
        (attachmentBaseCoprojection attachingMap family.boundaryToCells x) =
      attachmentBaseCoprojection (standardAttachingMap family attachingMap)
        (StandardAttachment.boundaryToCells (criticalCellDimension family)) x :=
  by
    have h := ConcreteCategory.congr_hom (pushout.inl_desc
      (TopCat.ofHom (attachmentBaseCoprojection
        (standardAttachingMap family attachingMap)
        (StandardAttachment.boundaryToCells (criticalCellDimension family))))
      (TopCat.ofHom (criticalCellsToStandardPushout family attachingMap))
      (criticalCellPushoutToStandard_condition family attachingMap)) x
    change criticalCellPushoutToStandard family attachingMap
        (attachmentBaseCoprojection attachingMap family.boundaryToCells x) =
      attachmentBaseCoprojection (standardAttachingMap family attachingMap)
        (StandardAttachment.boundaryToCells (criticalCellDimension family)) x at h
    exact h

@[simp]
theorem criticalCellPushoutToStandard_cell
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) (z : family.CellSpace) :
    criticalCellPushoutToStandard family attachingMap
        (attachmentCellCoprojection attachingMap family.boundaryToCells z) =
      attachmentCellCoprojection (standardAttachingMap family attachingMap)
        (StandardAttachment.boundaryToCells (criticalCellDimension family))
        (criticalCellFamilyHomeomorphStandard family z) :=
  by
    have h := ConcreteCategory.congr_hom (pushout.inr_desc
      (TopCat.ofHom (attachmentBaseCoprojection
        (standardAttachingMap family attachingMap)
        (StandardAttachment.boundaryToCells (criticalCellDimension family))))
      (TopCat.ofHom (criticalCellsToStandardPushout family attachingMap))
      (criticalCellPushoutToStandard_condition family attachingMap)) z
    change criticalCellPushoutToStandard family attachingMap
        (attachmentCellCoprojection attachingMap family.boundaryToCells z) =
      criticalCellsToStandardPushout family attachingMap z at h
    exact h

@[simp]
theorem standardPushoutToCriticalCells_base
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) (x : A) :
    standardPushoutToCriticalCells family attachingMap
        (attachmentBaseCoprojection (standardAttachingMap family attachingMap)
          (StandardAttachment.boundaryToCells (criticalCellDimension family)) x) =
      attachmentBaseCoprojection attachingMap family.boundaryToCells x :=
  by
    have h := ConcreteCategory.congr_hom (pushout.inl_desc
      (TopCat.ofHom (attachmentBaseCoprojection attachingMap family.boundaryToCells))
      (TopCat.ofHom (standardCellsToCriticalPushout family attachingMap))
      (standardPushoutToCriticalCells_condition family attachingMap)) x
    change standardPushoutToCriticalCells family attachingMap
        (attachmentBaseCoprojection (standardAttachingMap family attachingMap)
          (StandardAttachment.boundaryToCells (criticalCellDimension family)) x) =
      attachmentBaseCoprojection attachingMap family.boundaryToCells x at h
    exact h

@[simp]
theorem standardPushoutToCriticalCells_cell
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A))
    (z : StandardAttachment.CellSpace (criticalCellDimension family)) :
    standardPushoutToCriticalCells family attachingMap
        (attachmentCellCoprojection (standardAttachingMap family attachingMap)
          (StandardAttachment.boundaryToCells (criticalCellDimension family)) z) =
      attachmentCellCoprojection attachingMap family.boundaryToCells
        ((criticalCellFamilyHomeomorphStandard family).symm z) :=
  by
    have h := ConcreteCategory.congr_hom (pushout.inr_desc
      (TopCat.ofHom (attachmentBaseCoprojection attachingMap family.boundaryToCells))
      (TopCat.ofHom (standardCellsToCriticalPushout family attachingMap))
      (standardPushoutToCriticalCells_condition family attachingMap)) z
    change standardPushoutToCriticalCells family attachingMap
        (attachmentCellCoprojection (standardAttachingMap family attachingMap)
          (StandardAttachment.boundaryToCells (criticalCellDimension family)) z) =
      standardCellsToCriticalPushout family attachingMap z at h
    exact h

noncomputable def criticalCellPushoutIsoStandard
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    TopCat.of (AttachmentPushout attachingMap family.boundaryToCells) ≅
      TopCat.of (StandardAttachment.Pushout (criticalCellDimension family)
        (standardAttachingMap family attachingMap)) where
  hom := criticalCellPushoutToStandard family attachingMap
  inv := standardPushoutToCriticalCells family attachingMap
  hom_inv_id := by
    apply pushout.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      change standardPushoutToCriticalCells family attachingMap
        (criticalCellPushoutToStandard family attachingMap
          (attachmentBaseCoprojection attachingMap family.boundaryToCells x)) =
        attachmentBaseCoprojection attachingMap family.boundaryToCells x
      rw [criticalCellPushoutToStandard_base, standardPushoutToCriticalCells_base]
    · apply ConcreteCategory.hom_ext
      intro z
      change standardPushoutToCriticalCells family attachingMap
        (criticalCellPushoutToStandard family attachingMap
          (attachmentCellCoprojection attachingMap family.boundaryToCells z)) =
        attachmentCellCoprojection attachingMap family.boundaryToCells z
      rw [criticalCellPushoutToStandard_cell, standardPushoutToCriticalCells_cell]
      exact congrArg (attachmentCellCoprojection attachingMap family.boundaryToCells)
        ((criticalCellFamilyHomeomorphStandard family).symm_apply_apply z)
  inv_hom_id := by
    apply pushout.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      change criticalCellPushoutToStandard family attachingMap
        (standardPushoutToCriticalCells family attachingMap
          (attachmentBaseCoprojection (standardAttachingMap family attachingMap)
            (StandardAttachment.boundaryToCells (criticalCellDimension family)) x)) =
        attachmentBaseCoprojection (standardAttachingMap family attachingMap)
          (StandardAttachment.boundaryToCells (criticalCellDimension family)) x
      rw [standardPushoutToCriticalCells_base, criticalCellPushoutToStandard_base]
    · apply ConcreteCategory.hom_ext
      intro z
      change criticalCellPushoutToStandard family attachingMap
        (standardPushoutToCriticalCells family attachingMap
          (attachmentCellCoprojection (standardAttachingMap family attachingMap)
            (StandardAttachment.boundaryToCells (criticalCellDimension family)) z)) =
        attachmentCellCoprojection (standardAttachingMap family attachingMap)
          (StandardAttachment.boundaryToCells (criticalCellDimension family)) z
      rw [standardPushoutToCriticalCells_cell, criticalCellPushoutToStandard_cell]
      exact congrArg (attachmentCellCoprojection
        (standardAttachingMap family attachingMap)
        (StandardAttachment.boundaryToCells (criticalCellDimension family)))
          ((criticalCellFamilyHomeomorphStandard family).apply_symm_apply z)

noncomputable def criticalCellAttachmentPair
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) : TopPair :=
  TopPair.of
    (TopCat.ofHom (attachmentBaseCoprojection attachingMap family.boundaryToCells))
    (MorseFiniteModel.attachmentBaseCoprojection_isClosedEmbedding attachingMap
      family.boundaryToCells (boundaryToCells_isClosedEmbedding family)).isEmbedding

noncomputable def criticalCellAttachmentPairIsoStandard
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) :
    criticalCellAttachmentPair family attachingMap ≅
      StandardAttachment.attachmentBasePair (criticalCellDimension family)
        (standardAttachingMap family attachingMap) :=
  CategoryTheory.MorphismProperty.Arrow.isoMk
    (Iso.refl (TopCat.of A))
    (criticalCellPushoutIsoStandard family attachingMap) (by
      ext x
      exact (criticalCellPushoutToStandard_base family attachingMap x).symm)

noncomputable def criticalCellFamilyPairIsoStandard
    (family : SimultaneousLocalAttachments I f data c) :
    criticalCellFamilyPair family ≅
      sigmaTopPair
        (fun x => CellHomology.standardCellPair (criticalCellDimension family x)) :=
  CategoryTheory.MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo (criticalCellBoundaryFamilyHomeomorphStandard family))
    (TopCat.isoOfHomeo (criticalCellFamilyHomeomorphStandard family)) (by
      ext z
      exact criticalCellFamilyHomeomorph_boundary_commutes family z)

noncomputable def criticalCellPushoutRelativeHomologyIso
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    (attachingMap : C(family.CellBoundarySpace, A)) (n : ℕ) :
    RelativeSingularHomology (criticalCellAttachmentPair family attachingMap) n ≅
      RelativeSingularHomology (criticalCellFamilyPair family) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
      (ComplexShape.down ℕ) n).mapIso
        (relativeSingularChainFunctor.mapIso
          (criticalCellAttachmentPairIsoStandard family attachingMap)) ≪≫
    StandardAttachment.standardPushoutRelativeHomologyIso
      (criticalCellDimension family) (standardAttachingMap family attachingMap) n ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
      (ComplexShape.down ℕ) n).mapIso
      (relativeSingularChainFunctor.mapIso
          (criticalCellFamilyPairIsoStandard family))).symm

noncomputable instance criticalCellPushoutRelativeHomology_finite
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    [Fintype (CriticalFiber I f data c)]
    (attachingMap : C(family.CellBoundarySpace, A)) (n : ℕ) :
    Module.Finite ℝ
      (RelativeSingularHomology
        (criticalCellAttachmentPair family attachingMap) n) :=
  FiniteDimensional.of_injective
    (criticalCellPushoutRelativeHomologyIso family attachingMap n).toLinearEquiv.toLinearMap
    (criticalCellPushoutRelativeHomologyIso family attachingMap n).toLinearEquiv.injective

noncomputable def criticalCellPushoutRelativeHomologyFreeIso
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    [Fintype (CriticalFiber I f data c)]
    (attachingMap : C(family.CellBoundarySpace, A)) (n : ℕ) :
    RelativeSingularHomology
        (criticalCellAttachmentPair family attachingMap) n ≃ₗ[ℝ]
      degreeCellModule family n :=
  (criticalCellPushoutRelativeHomologyIso family attachingMap n).toLinearEquiv.trans
    (criticalCellFamilyRelativeHomologyFreeIso family n)

theorem criticalCellPushoutRelativeHomology_finrank
    {A : Type} [TopologicalSpace A]
    (family : SimultaneousLocalAttachments I f data c)
    [Fintype (CriticalFiber I f data c)]
    (attachingMap : C(family.CellBoundarySpace, A)) (n : ℕ) :
    Module.finrank ℝ
        (RelativeSingularHomology (criticalCellAttachmentPair family attachingMap) n) =
      Fintype.card {x : CriticalFiber I f data c // morseIndex I f x.1 = n} := by
  rw [(criticalCellPushoutRelativeHomologyIso family attachingMap n).toLinearEquiv.finrank_eq]
  exact criticalCellFamilyRelativeHomology_finrank family n

theorem crossingCellAttachmentRelativeHomology_finrank
    {A : Type} [TopologicalSpace A]
    (attachment : CrossingCellAttachment I f data c)
    [Fintype (CriticalFiber I f data c)]
    (attachingMap : C(attachment.CellBoundarySpace, A)) (n : ℕ) :
    Module.finrank ℝ
        (RelativeSingularHomology
          (criticalCellAttachmentPair attachment.family attachingMap) n) =
      Fintype.card {x : CriticalFiber I f data c // morseIndex I f x.1 = n} := by
  exact criticalCellPushoutRelativeHomology_finrank attachment.family attachingMap n

theorem crossingCellAttachmentRelativeHomology_finrank_ncard
    {A : Type} [TopologicalSpace A]
    (attachment : CrossingCellAttachment I f data c)
    (attachingMap : C(attachment.CellBoundarySpace, A)) (n : ℕ) :
    Module.finrank ℝ
        (RelativeSingularHomology
          (criticalCellAttachmentPair attachment.family attachingMap) n) =
      Set.ncard {x : CriticalFiber I f data c | morseIndex I f x.1 = n} := by
  classical
  letI : Fintype (CriticalFiber I f data c) := attachment.fiberFintype
  rw [crossingCellAttachmentRelativeHomology_finrank attachment attachingMap n]
  exact Set.fintypeCard_eq_ncard
    {x : CriticalFiber I f data c | morseIndex I f x.1 = n}

end CriticalCells

abbrev morseModelStepDegreeNewLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (k : ℕ) :=
  {x : CriticalPointLabel I f //
    (x ∈ step.target.labels ∧ x ∉ step.source.labels) ∧
      step.target.cellDimension x = k}

abbrev morseModelStepDegreeNewLabelModule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (k : ℕ) :=
  morseModelStepDegreeNewLabels step k →₀ ℝ

noncomputable instance morseModelStepDegreeNewLabelsFintype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (k : ℕ) :
    Fintype (morseModelStepDegreeNewLabels step k) := by
  classical
  letI := criticalPointFintype hf
  exact Fintype.ofFinite _

noncomputable def morseModelCrossingDegreeCellsEquivNewLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt edge.left = data.crossingLower c)
    (upper_eq : data.filtrationLevelAt edge.right = data.crossingUpper c)
    (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
      data.filtrationLevelAt edge.left ≤ f x →
      f x ≤ data.filtrationLevelAt edge.right → f x = c.1)
    (transition_eq : step.transition =
      .crossing c lower_eq upper_eq exactCriticalValue)
    (attachment : CrossingCellAttachment I f data c)
    (newLabelEquiv : CriticalFiber I f data c ≃
      {x // x ∈ addCriticalFiberLabels hf data c step.source.labels ∧
        x ∉ step.source.labels})
    (target_labels : (step.source.advance hf data step.transition).labels =
      addCriticalFiberLabels hf data c step.source.labels)
    (new_label_dimension : ∀ x : CriticalFiber I f data c,
      (step.source.advance hf data step.transition).cellDimension
          (newLabelEquiv x).1 = morseIndex I f x.1)
    (k : ℕ) :
    CriticalCells.degreeCells attachment.family k ≃
      morseModelStepDegreeNewLabels step k := by
  rcases step with ⟨source, transition, target, target_eq, map, map_eq,
    comparison, isEmbedding, kind⟩
  dsimp only [morseModelStepDegreeNewLabels]
  change transition = .crossing c lower_eq upper_eq exactCriticalValue at transition_eq
  subst transition
  change target = source.advance hf data
    (.crossing c lower_eq upper_eq exactCriticalValue) at target_eq
  subst target
  let toNew : CriticalCells.degreeCells attachment.family k →
      morseModelStepDegreeNewLabels
        { source := source
          transition := .crossing c lower_eq upper_eq exactCriticalValue
          target := source.advance hf data
            (.crossing c lower_eq upper_eq exactCriticalValue)
          target_eq := rfl
          map := map
          map_eq := map_eq
          comparison := comparison
          isEmbedding := isEmbedding
          kind := kind } k := fun x =>
    ⟨(newLabelEquiv x.1).1,
      ⟨⟨by
          rw [target_labels]
          exact (newLabelEquiv x.1).2.1,
        (newLabelEquiv x.1).2.2⟩,
       (new_label_dimension x.1).trans x.2⟩⟩
  let fromNew : morseModelStepDegreeNewLabels
        { source := source
          transition := .crossing c lower_eq upper_eq exactCriticalValue
          target := source.advance hf data
            (.crossing c lower_eq upper_eq exactCriticalValue)
          target_eq := rfl
          map := map
          map_eq := map_eq
          comparison := comparison
          isEmbedding := isEmbedding
          kind := kind } k →
      CriticalCells.degreeCells attachment.family k := fun y =>
    let y' : {x // x ∈ addCriticalFiberLabels hf data c source.labels ∧
        x ∉ source.labels} := ⟨y.1, by
      constructor
      · rw [← target_labels]
        exact y.2.1.1
      · exact y.2.1.2⟩
    ⟨newLabelEquiv.symm y', by
      have hdim := new_label_dimension (newLabelEquiv.symm y')
      rw [newLabelEquiv.apply_symm_apply y'] at hdim
      exact hdim.symm.trans y.2.2⟩
  exact
    { toFun := toNew
      invFun := fromNew
      left_inv := by
        intro x
        apply Subtype.ext
        exact newLabelEquiv.symm_apply_apply x.1
      right_inv := by
        intro y
        apply Subtype.ext
        dsimp only [toNew, fromNew]
        exact congrArg Subtype.val (newLabelEquiv.apply_symm_apply
          ⟨y.1, by
            constructor
            · rw [← target_labels]
              exact y.2.1.1
            · exact y.2.1.2⟩) }

noncomputable def morseModelCrossingPairIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt edge.left = data.crossingLower c)
    (upper_eq : data.filtrationLevelAt edge.right = data.crossingUpper c)
    (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
      data.filtrationLevelAt edge.left ≤ f x →
      f x ≤ data.filtrationLevelAt edge.right → f x = c.1)
    (transition_eq : step.transition =
      .crossing c lower_eq upper_eq exactCriticalValue)
    (attachment : CrossingCellAttachment I f data c)
    (attachment_eq : attachment = crossingAttachment hf data c) :
    step.pair ≅ CriticalCells.criticalCellAttachmentPair attachment.family
      (((step.source.crossingStageEquivalence c lower_eq).trans
        attachment.lowerFlankEquivalence).invFun.comp
        attachment.family.attachingMap) := by
  rcases step with ⟨source, transition, target, target_eq, map, map_eq,
    comparison, isEmbedding, kind⟩
  dsimp only [MorseModelStep.pair]
  change transition = .crossing c lower_eq upper_eq exactCriticalValue at transition_eq
  subst transition
  subst attachment
  change target = source.advance hf data
    (.crossing c lower_eq upper_eq exactCriticalValue) at target_eq
  subst target
  have hmap : map = source.stepMap hf data
      (.crossing c lower_eq upper_eq exactCriticalValue) := eq_of_heq map_eq
  subst map
  exact Iso.refl _

noncomputable def morseModelCrossingRelativeHomologyIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt edge.left = data.crossingLower c)
    (upper_eq : data.filtrationLevelAt edge.right = data.crossingUpper c)
    (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
      data.filtrationLevelAt edge.left ≤ f x →
      f x ≤ data.filtrationLevelAt edge.right → f x = c.1)
    (transition_eq : step.transition =
      .crossing c lower_eq upper_eq exactCriticalValue)
    (attachment : CrossingCellAttachment I f data c)
    (attachment_eq : attachment = crossingAttachment hf data c)
    (newLabelEquiv : CriticalFiber I f data c ≃
      {x // x ∈ addCriticalFiberLabels hf data c step.source.labels ∧
        x ∉ step.source.labels})
    (target_labels : (step.source.advance hf data step.transition).labels =
      addCriticalFiberLabels hf data c step.source.labels)
    (new_label_dimension : ∀ x : CriticalFiber I f data c,
      (step.source.advance hf data step.transition).cellDimension
          (newLabelEquiv x).1 = morseIndex I f x.1)
    (k : ℕ) :
    RelativeSingularHomology step.pair k ≃ₗ[ℝ]
      morseModelStepDegreeNewLabelModule step k := by
  letI : Fintype (CriticalFiber I f data c) := attachment.fiberFintype
  let attachingMap := (((step.source.crossingStageEquivalence c lower_eq).trans
    attachment.lowerFlankEquivalence).invFun.comp attachment.family.attachingMap)
  exact (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
      (ComplexShape.down ℕ) k).mapIso
        (relativeSingularChainFunctor.mapIso
          (morseModelCrossingPairIso step c lower_eq upper_eq exactCriticalValue
            transition_eq attachment attachment_eq))).toLinearEquiv.trans
      (CriticalCells.criticalCellPushoutRelativeHomologyFreeIso
        attachment.family attachingMap k)).trans
    (Finsupp.domLCongr (morseModelCrossingDegreeCellsEquivNewLabels step c
      lower_eq upper_eq exactCriticalValue transition_eq attachment newLabelEquiv
      target_labels new_label_dimension k))

theorem morseModelCrossingRelativeHomology_finrank_of_kind
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt edge.left = data.crossingLower c)
    (upper_eq : data.filtrationLevelAt edge.right = data.crossingUpper c)
    (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
      data.filtrationLevelAt edge.left ≤ f x →
      f x ≤ data.filtrationLevelAt edge.right → f x = c.1)
    (transition_eq : step.transition =
      .crossing c lower_eq upper_eq exactCriticalValue)
    (attachment : CrossingCellAttachment I f data c)
    (attachment_eq : attachment = crossingAttachment hf data c)
    (newLabelEquiv : CriticalFiber I f data c ≃
      {x // x ∈ addCriticalFiberLabels hf data c step.source.labels ∧
        x ∉ step.source.labels})
    (target_labels : (step.source.advance hf data step.transition).labels =
      addCriticalFiberLabels hf data c step.source.labels)
    (new_label_dimension : ∀ x : CriticalFiber I f data c,
      (step.source.advance hf data step.transition).cellDimension
          (newLabelEquiv x).1 = morseIndex I f x.1)
    (k : ℕ) :
    Module.finrank ℝ (RelativeSingularHomology step.pair k) =
      Fintype.card (morseModelStepDegreeNewLabels step k) := by
  rw [(morseModelCrossingRelativeHomologyIso step c lower_eq upper_eq
    exactCriticalValue transition_eq attachment attachment_eq newLabelEquiv
    target_labels new_label_dimension k).finrank_eq]
  exact Module.finrank_finsupp_self ℝ

noncomputable def morseModelIdentityPair (X : TopCat) : TopPair :=
  TopPair.of (𝟙 X) Topology.IsEmbedding.id

theorem morseModelIdentityPairRelativeChainComplex_isZero (X : TopCat) :
    IsZero (relativeSingularChainComplex (morseModelIdentityPair X)) := by
  change IsZero (cokernel (RealSingularChainFunctor.map (𝟙 X)))
  apply isZero_cokernel_of_epi

theorem morseModelIdentityPairRelativeHomology_isZero (X : TopCat) (k : ℕ) :
    IsZero (RelativeSingularHomology (morseModelIdentityPair X) k) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
    (ComplexShape.down ℕ) k).map_isZero
      (morseModelIdentityPairRelativeChainComplex_isZero X)

noncomputable def morseModelCriticalFreePairIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (order : data.filtrationLevelAt edge.left <
      data.filtrationLevelAt edge.right)
    (interval : data.CriticalFreeInterval
      (data.filtrationLevelAt edge.left) (data.filtrationLevelAt edge.right))
    (transition_eq : step.transition = .criticalFree order interval) :
    step.pair ≅ morseModelIdentityPair step.source.space := by
  rcases step with ⟨source, transition, target, target_eq, map, map_eq,
    comparison, isEmbedding, kind⟩
  dsimp only [MorseModelStep.pair, morseModelIdentityPair]
  change transition = .criticalFree order interval at transition_eq
  subst transition
  change target = source.advance hf data (.criticalFree order interval) at target_eq
  subst target
  have hmap : map = source.stepMap hf data (.criticalFree order interval) :=
    eq_of_heq map_eq
  subst map
  exact Iso.refl _

theorem morseModelCriticalFreeRelativeChainComplex_isZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (order : data.filtrationLevelAt edge.left <
      data.filtrationLevelAt edge.right)
    (interval : data.CriticalFreeInterval
      (data.filtrationLevelAt edge.left) (data.filtrationLevelAt edge.right))
    (transition_eq : step.transition = .criticalFree order interval) :
    IsZero (relativeSingularChainComplex step.pair) :=
  IsZero.of_iso (morseModelIdentityPairRelativeChainComplex_isZero step.source.space)
    (relativeSingularChainFunctor.mapIso
      (morseModelCriticalFreePairIso step order interval transition_eq))

theorem morseModelCriticalFreeRelativeHomology_isZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (order : data.filtrationLevelAt edge.left <
      data.filtrationLevelAt edge.right)
    (interval : data.CriticalFreeInterval
      (data.filtrationLevelAt edge.left) (data.filtrationLevelAt edge.right))
    (transition_eq : step.transition = .criticalFree order interval) (k : ℕ) :
    IsZero (RelativeSingularHomology step.pair k) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
    (ComplexShape.down ℕ) k).map_isZero
      (morseModelCriticalFreeRelativeChainComplex_isZero
        step order interval transition_eq)

theorem morseModelCriticalFreeRelativeHomology_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (order : data.filtrationLevelAt edge.left <
      data.filtrationLevelAt edge.right)
    (interval : data.CriticalFreeInterval
      (data.filtrationLevelAt edge.left) (data.filtrationLevelAt edge.right))
    (transition_eq : step.transition = .criticalFree order interval) (k : ℕ) :
    Module.finrank ℝ (RelativeSingularHomology step.pair k) = 0 := by
  let hzero := morseModelCriticalFreeRelativeHomology_isZero
    step order interval transition_eq k
  letI : Subsingleton (RelativeSingularHomology step.pair k) :=
    ModuleCat.subsingleton_of_isZero hzero
  letI : Module.Finite ℝ (RelativeSingularHomology step.pair k) :=
    FiniteDimensional.of_surjective
      (0 : ℝ →ₗ[ℝ] RelativeSingularHomology step.pair k)
      (fun y => ⟨0, Subsingleton.elim _ _⟩)
  rw [Module.finrank_eq_zero_iff]
  intro x
  exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩

noncomputable def morseModelStepRelativeCellCount
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (k : ℕ) : ℕ :=
  match step.kind with
  | .criticalFree .. => 0
  | .crossing .. => Fintype.card (morseModelStepDegreeNewLabels step k)

theorem morseModelStepRelativeHomology_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (k : ℕ) :
    Module.finrank ℝ (RelativeSingularHomology step.pair k) =
      morseModelStepRelativeCellCount step k := by
  cases hkind : step.kind with
  | criticalFree order interval transition_eq =>
    simp only [morseModelStepRelativeCellCount, hkind]
    exact morseModelCriticalFreeRelativeHomology_finrank
      step order interval transition_eq k
  | crossing c lower_eq upper_eq exactCriticalValue transition_eq attachment
      attachment_eq newLabelEquiv labels_disjoint target_labels
      attachment_dimension new_label_dimension =>
    simp only [morseModelStepRelativeCellCount, hkind]
    exact morseModelCrossingRelativeHomology_finrank_of_kind step c lower_eq upper_eq
      exactCriticalValue transition_eq attachment attachment_eq newLabelEquiv
      target_labels new_label_dimension k

theorem morseModelCrossingRelativeHomology_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ}
    (hf : IsMorseFunction I f) (data : CriticalValueFiltration I f)
    (edge : data.AdjacentIndex) (source : MorseModelStage I f data edge.left)
    (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt edge.left = data.crossingLower c)
    (upper_eq : data.filtrationLevelAt edge.right = data.crossingUpper c)
    (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
      data.filtrationLevelAt edge.left ≤ f x →
      f x ≤ data.filtrationLevelAt edge.right → f x = c.1)
    (n : ℕ) :
    Module.finrank ℝ
        (RelativeSingularHomology
          (MorseModelStep.ofSource hf data edge source
            (.crossing c lower_eq upper_eq exactCriticalValue)).pair n) =
      Set.ncard {x : CriticalFiber I f data c | morseIndex I f x.1 = n} := by
  classical
  let step := MorseModelStep.ofSource hf data edge source
    (.crossing c lower_eq upper_eq exactCriticalValue)
  let attachment := crossingAttachment hf data c
  have hdisjoint := source.disjoint_criticalFiberLabels hf data c lower_eq
  let newLabelEquiv :=
    criticalFiberNewLabelEquiv hf data c source.labels hdisjoint
  letI : Fintype (CriticalFiber I f data c) := attachment.fiberFintype
  letI degreeFintype : Fintype (CriticalCells.degreeCells attachment.family n) :=
    Fintype.ofFinite _
  calc
    Module.finrank ℝ (RelativeSingularHomology step.pair n) =
        Fintype.card (morseModelStepDegreeNewLabels step n) :=
      morseModelCrossingRelativeHomology_finrank_of_kind step c lower_eq upper_eq
        exactCriticalValue rfl attachment rfl newLabelEquiv rfl
        (fun x => source.cellDimension_eq (newLabelEquiv x).1) n
    _ = Fintype.card (CriticalCells.degreeCells attachment.family n) :=
      (Fintype.card_congr
        (morseModelCrossingDegreeCellsEquivNewLabels step c lower_eq upper_eq
          exactCriticalValue rfl attachment newLabelEquiv rfl
          (fun x => source.cellDimension_eq (newLabelEquiv x).1) n)).symm
    _ = Set.ncard {x : CriticalFiber I f data c | morseIndex I f x.1 = n} :=
      @Set.fintypeCard_eq_ncard _
        {x : CriticalFiber I f data c | morseIndex I f x.1 = n} degreeFintype

end
end SingularExcision
end Submission
