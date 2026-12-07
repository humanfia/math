import Submission.SingularExcision.PairHomotopy
import Submission.MorseFiniteModel
import Mathlib.CategoryTheory.Limits.Types.Pushouts

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MorseModel

universe u

noncomputable def subtypeSumHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X ⊕ Y → Prop) :
    {z // p z} ≃ₜ {x // p (.inl x)} ⊕ {y // p (.inr y)} := by
  let e := Equiv.subtypeSum (p := p)
  have hcontinuous : Continuous e.symm := by
    apply continuous_sum_dom.mpr
    constructor
    · exact Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk (continuous_inr.comp continuous_subtype_val) _
  have hopen : IsOpenMap e.symm := by
    have heq : (e.symm : {x // p (.inl x)} ⊕ {y // p (.inr y)} → {z // p z}) =
        Sum.elim
          (fun x : {x // p (.inl x)} => (⟨.inl x.1, x.2⟩ : {z // p z}))
          (fun y : {y // p (.inr y)} => (⟨.inr y.1, y.2⟩ : {z // p z})) := by
      funext z
      cases z <;> rfl
    rw [heq]
    apply isOpenMap_sumElim.mpr
    constructor
    · exact (Set.restrictPreimage_isOpenEmbedding _
        Topology.IsOpenEmbedding.inl).isOpenMap
    · exact (Set.restrictPreimage_isOpenEmbedding _
        Topology.IsOpenEmbedding.inr).isOpenMap
  exact (e.symm.toHomeomorphOfContinuousOpen hcontinuous hopen).symm

noncomputable def subtypeSigmaHomeomorph
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (p : (Σ i, X i) → Prop) :
    {z // p z} ≃ₜ Σ i, {x : X i // p ⟨i, x⟩} := by
  let e : {z // p z} ≃ Σ i, {x : X i // p ⟨i, x⟩} := {
    toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
    invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hcontinuous : Continuous e.symm := by
    apply continuous_sigma
    intro i
    exact Continuous.subtype_mk
      (continuous_sigmaMk.comp continuous_subtype_val) _
  have hopen : IsOpenMap e.symm := by
    have heq : (e.symm : (Σ i, {x : X i // p ⟨i, x⟩}) → {z // p z}) =
        fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩ := rfl
    rw [heq, isOpenMap_sigma]
    intro i
    exact (Set.restrictPreimage_isOpenEmbedding _
      Topology.IsOpenEmbedding.sigmaMk).isOpenMap
  exact (e.symm.toHomeomorphOfContinuousOpen hcontinuous hopen).symm

lemma attachmentCell_eq_cell_of_not_boundary
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) (hi : Function.Injective i)
    {d d' : D} (hd : d ∉ Set.range i)
    (h : attachmentCellCoprojection a i d = attachmentCellCoprojection a i d') :
    d = d' := by
  let hpush : IsPushout
      ((forget TopCat).map (TopCat.ofHom i)) ((forget TopCat).map (TopCat.ofHom a))
      ((forget TopCat).map (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)))
      ((forget TopCat).map (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i))) :=
    ((IsPushout.of_hasPushout (TopCat.ofHom a) (TopCat.ofHom i)).flip).map
      (forget TopCat)
  let explicit := CategoryTheory.Limits.Types.Pushout.cocone
    ((forget TopCat).map (TopCat.ofHom i))
    ((forget TopCat).map (TopCat.ofHom a))
  let e := hpush.isColimit.coconePointUniqueUpToIso
    (CategoryTheory.Limits.Types.Pushout.isColimitCocone _ _)
  have hleft :
      hpush.cocone.ι.app WalkingSpan.left ≫ e.hom = explicit.ι.app WalkingSpan.left :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hpush.isColimit
      (CategoryTheory.Limits.Types.Pushout.isColimitCocone _ _) WalkingSpan.left
  have heq : explicit.inl d = explicit.inl d' := by
    have hmapped := congrArg e.hom.hom h
    calc
      explicit.inl d =
          e.hom.hom
            ((pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom d) :=
        (ConcreteCategory.congr_hom hleft d).symm
      _ = e.hom.hom
            ((pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)).hom d') :=
        hmapped
      _ = explicit.inl d' :=
        ConcreteCategory.congr_hom hleft d'
  haveI : Mono ((forget TopCat).map (TopCat.ofHom i)) :=
    (CategoryTheory.mono_iff_injective _).2 hi
  have hrel := (CategoryTheory.Limits.Types.Pushout.quot_mk_eq_iff
    ((forget TopCat).map (TopCat.ofHom i))
    ((forget TopCat).map (TopCat.ofHom a))
    (Sum.inl d) (Sum.inl d')).mp heq
  rw [CategoryTheory.Limits.Types.Pushout.inl_rel'_inl_iff] at hrel
  rcases hrel with hdd | ⟨s, s', hs, hds, hds'⟩
  · exact hdd
  · exact (hd ⟨s, hds.symm⟩).elim

private lemma continuous_of_isEmpty
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty X] (f : X → Y) : Continuous f := by
  rw [continuous_def]
  intro s hs
  have hempty : f ⁻¹' s = ∅ := by
    ext x
    exact isEmptyElim x
  rw [hempty]
  exact isOpen_empty

private noncomputable def sumHomeomorphOfIsEmptyLeft
    (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X] :
    X ⊕ Y ≃ₜ Y where
  toFun := Sum.elim isEmptyElim id
  invFun := Sum.inr
  left_inv z := by
    cases z with
    | inl x => exact isEmptyElim x
    | inr y => rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.sumElim
    (continuous_of_isEmpty fun x : X => (isEmptyElim x : Y))
    continuous_id
  continuous_invFun := continuous_inr

abbrev attachmentBaseImage
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) : Set (MorseModel.AttachmentPushout a i) :=
  Set.range (MorseModel.attachmentBaseCoprojection a i)

abbrev AttachmentBaseComplement
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :=
  ↥(attachmentBaseImage a i)ᶜ

abbrev AttachmentCellComplement
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :=
  {d : D // MorseModel.attachmentCellCoprojection a i d ∉ attachmentBaseImage a i}

noncomputable def attachmentCellComplementMap
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :
    C(AttachmentCellComplement a i, AttachmentBaseComplement a i) where
  toFun d := ⟨MorseModel.attachmentCellCoprojection a i d.1, d.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((MorseModel.attachmentCellCoprojection a i).continuous.comp continuous_subtype_val) _

private noncomputable def attachmentComplementPreimageHomeomorph
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) :
    {z : A ⊕ D //
      MorseModel.sumToAttachmentPushout a i z ∈ (attachmentBaseImage a i)ᶜ} ≃ₜ
      AttachmentCellComplement a i := by
  let p : A ⊕ D → Prop := fun z =>
    MorseModel.sumToAttachmentPushout a i z ∈ (attachmentBaseImage a i)ᶜ
  let LeftPart := {x : A // p (.inl x)}
  let RightPart := {d : D // p (.inr d)}
  letI : IsEmpty LeftPart := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
  change {z : A ⊕ D // p z} ≃ₜ RightPart
  exact (subtypeSumHomeomorph p).trans
    (sumHomeomorphOfIsEmptyLeft LeftPart RightPart)

theorem attachmentCellComplementMap_bijective
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) (hi : Function.Injective i) :
    Function.Bijective (attachmentCellComplementMap a i) := by
  constructor
  · intro d d' h
    apply Subtype.ext
    apply attachmentCell_eq_cell_of_not_boundary a i hi
    · rintro ⟨s, hs⟩
      apply d.2
      refine ⟨a s, ?_⟩
      calc
        MorseModel.attachmentBaseCoprojection a i (a s) =
            MorseModel.attachmentCellCoprojection a i (i s) :=
          ConcreteCategory.congr_hom
            (pushout.condition (f := TopCat.ofHom a) (g := TopCat.ofHom i)) s
        _ = MorseModel.attachmentCellCoprojection a i d := congrArg _ hs
    · exact congrArg Subtype.val h
  · intro p
    obtain ⟨z, hz⟩ := (MorseModel.isQuotientMap_sumToAttachmentPushout a i).surjective p.1
    cases z with
    | inl x =>
        exfalso
        exact p.2 ⟨x, hz⟩
    | inr d =>
        refine ⟨⟨d, ?_⟩, ?_⟩
        · intro hd
          exact p.2 ⟨hd.choose, hd.choose_spec.trans hz⟩
        · apply Subtype.ext
          exact hz

theorem attachmentCellComplementMap_isQuotientMap
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D))
    (hi : Topology.IsClosedEmbedding i) :
    Topology.IsQuotientMap (attachmentCellComplementMap a i) := by
  have hopen : IsOpen (attachmentBaseImage a i)ᶜ :=
    (MorseFiniteModel.attachmentBaseCoprojection_isClosedEmbedding a i hi).isClosed_range.isOpen_compl
  let q := (MorseModel.isQuotientMap_sumToAttachmentPushout a i).restrictPreimage_isOpen hopen
  let e := attachmentComplementPreimageHomeomorph a i
  have hq : Topology.IsQuotientMap
      ((attachmentBaseImage a i)ᶜ.restrictPreimage
        (MorseModel.sumToAttachmentPushout a i)) := q
  have he : Topology.IsQuotientMap e.symm := e.symm.isQuotientMap
  have hcomp := hq.comp he
  convert hcomp using 1
  funext d
  rfl

noncomputable def attachmentCellComplementHomeomorph
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D))
    (hi : Topology.IsClosedEmbedding i) :
    AttachmentCellComplement a i ≃ₜ AttachmentBaseComplement a i := by
  let hbij := attachmentCellComplementMap_bijective a i hi.injective
  let hquot := attachmentCellComplementMap_isQuotientMap a i hi
  exact (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (attachmentCellComplementMap a i).continuous
    (hquot.isCoinducing.isOpenMap_of_injective hbij.1)

@[simp]
theorem attachmentCellComplementHomeomorph_apply
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D))
    (hi : Topology.IsClosedEmbedding i) (d : AttachmentCellComplement a i) :
    attachmentCellComplementHomeomorph a i hi d =
      attachmentCellComplementMap a i d :=
  by
    apply Subtype.ext
    rfl

end

end Submission.SingularExcision
