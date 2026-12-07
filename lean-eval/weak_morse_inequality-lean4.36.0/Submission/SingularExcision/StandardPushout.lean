import Submission.SingularExcision.StandardAttachment

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MorseModel
open scoped ContinuousMap Topology

namespace StandardAttachment

variable {ι A : Type} [TopologicalSpace A] (dimension : ι → ℕ)

theorem boundaryToCells_isClosedEmbedding :
    Topology.IsClosedEmbedding (boundaryToCells dimension) := by
  let component : (i : ι) → CellHomology.StandardSphere (dimension i) →
      CellHomology.StandardDisk (dimension i) := fun i z =>
    ⟨z.1, Metric.sphere_subset_closedBall z.2⟩
  change Topology.IsClosedEmbedding
    (@Sigma.map ι ι
      (fun i => CellHomology.StandardSphere (dimension i))
      (fun i => CellHomology.StandardDisk (dimension i)) id component)
  refine ⟨?_, ?_⟩
  · rw [Topology.isEmbedding_sigmaMap Function.injective_id]
    intro i
    exact Topology.IsEmbedding.inclusion Metric.sphere_subset_closedBall
  · rw [isClosed_sigma_iff]
    intro i
    have hrange : (fun z : CellHomology.StandardDisk (dimension i) =>
        (⟨i, z⟩ : CellSpace dimension)) ⁻¹' Set.range
        (@Sigma.map ι ι
          (fun i => CellHomology.StandardSphere (dimension i))
          (fun i => CellHomology.StandardDisk (dimension i)) id component) =
        Set.range (component i) := by
      ext z
      constructor
      · rintro ⟨⟨j, y⟩, h⟩
        change (⟨j, component j y⟩ : CellSpace dimension) =
          (⟨i, z⟩ : CellSpace dimension) at h
        cases h
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨i, y⟩, rfl⟩
    rw [hrange]
    change IsClosed (Set.range (Set.inclusion Metric.sphere_subset_closedBall))
    rw [Set.range_inclusion]
    exact Metric.isClosed_sphere.preimage continuous_subtype_val

abbrev Pushout (attachingMap : C(BoundarySpace dimension, A)) :=
  AttachmentPushout attachingMap (boundaryToCells dimension)

lemma pushoutRadius_condition (attachingMap : C(BoundarySpace dimension, A)) :
    TopCat.ofHom attachingMap ≫ TopCat.ofHom (ContinuousMap.const A 1) =
      TopCat.ofHom (boundaryToCells dimension) ≫ TopCat.ofHom (cellRadius dimension) := by
  apply ConcreteCategory.hom_ext
  intro z
  change (1 : ℝ) = cellRadius dimension (boundaryToCells dimension z)
  rw [cellRadius_boundary]

noncomputable def pushoutRadius (attachingMap : C(BoundarySpace dimension, A)) :
    C(Pushout dimension attachingMap, ℝ) :=
  (pushout.desc
    (TopCat.ofHom (ContinuousMap.const A 1))
    (TopCat.ofHom (cellRadius dimension))
    (pushoutRadius_condition dimension attachingMap)).hom

@[simp]
lemma pushoutRadius_base (attachingMap : C(BoundarySpace dimension, A)) (x : A) :
    pushoutRadius dimension attachingMap
      (attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x) = 1 := by
  have h := ConcreteCategory.congr_hom (pushout.inl_desc
    (TopCat.ofHom (ContinuousMap.const A 1))
    (TopCat.ofHom (cellRadius dimension))
    (pushoutRadius_condition dimension attachingMap)) x
  rw [ConcreteCategory.comp_apply] at h
  exact h

@[simp]
lemma pushoutRadius_cell (attachingMap : C(BoundarySpace dimension, A))
    (z : CellSpace dimension) :
    pushoutRadius dimension attachingMap
      (attachmentCellCoprojection attachingMap (boundaryToCells dimension) z) =
      cellRadius dimension z := by
  have h := ConcreteCategory.congr_hom (pushout.inr_desc
    (TopCat.ofHom (ContinuousMap.const A 1))
    (TopCat.ofHom (cellRadius dimension))
    (pushoutRadius_condition dimension attachingMap)) z
  rw [ConcreteCategory.comp_apply] at h
  exact h

def baseNeighborhood (attachingMap : C(BoundarySpace dimension, A)) :
    Set (Pushout dimension attachingMap) :=
  {p | (2 : ℝ)⁻¹ < pushoutRadius dimension attachingMap p}

lemma baseNeighborhood_isOpen (attachingMap : C(BoundarySpace dimension, A)) :
    IsOpen (baseNeighborhood dimension attachingMap) :=
  isOpen_lt continuous_const (pushoutRadius dimension attachingMap).continuous

lemma base_mem_baseNeighborhood (attachingMap : C(BoundarySpace dimension, A))
    (x : A) :
    attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x ∈
      baseNeighborhood dimension attachingMap := by
  change (2 : ℝ)⁻¹ < pushoutRadius dimension attachingMap _
  rw [pushoutRadius_base]
  norm_num

lemma cell_mem_baseNeighborhood_iff (attachingMap : C(BoundarySpace dimension, A))
    (z : CellSpace dimension) :
    attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
        baseNeighborhood dimension attachingMap ↔
      (2 : ℝ)⁻¹ < cellRadius dimension z := by
  change (2 : ℝ)⁻¹ < pushoutRadius dimension attachingMap _ ↔ _
  rw [pushoutRadius_cell]

abbrev NeighborhoodPreimage (attachingMap : C(BoundarySpace dimension, A)) :=
  ↥(sumToAttachmentPushout attachingMap (boundaryToCells dimension) ⁻¹'
    baseNeighborhood dimension attachingMap)

noncomputable def neighborhoodPreimageSplit
    (attachingMap : C(BoundarySpace dimension, A)) :
    NeighborhoodPreimage dimension attachingMap ≃ₜ
      {x : A // attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x ∈
        baseNeighborhood dimension attachingMap} ⊕
      {z : CellSpace dimension //
        attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
          baseNeighborhood dimension attachingMap} :=
  subtypeSumHomeomorph fun z =>
    sumToAttachmentPushout attachingMap (boundaryToCells dimension) z ∈
      baseNeighborhood dimension attachingMap

noncomputable def preimageToBaseOnSplit
    (attachingMap : C(BoundarySpace dimension, A)) :
    C({x : A // attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x ∈
          baseNeighborhood dimension attachingMap} ⊕
        {z : CellSpace dimension //
          attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
            baseNeighborhood dimension attachingMap}, A) where
  toFun
    | .inl x => x.1
    | .inr z => attachingMap (radialProjection dimension
        ⟨z.1.1, ⟨z.1.2, (cell_mem_baseNeighborhood_iff dimension attachingMap z.1).mp z.2⟩⟩)
  continuous_toFun := continuous_sum_dom.mpr ⟨continuous_subtype_val, by
    let split := subtypeSigmaHomeomorph (fun z : CellSpace dimension =>
      attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
        baseNeighborhood dimension attachingMap)
    let componentwise : C((Σ i, {z : CellHomology.StandardDisk (dimension i) //
        attachmentCellCoprojection attachingMap (boundaryToCells dimension) ⟨i, z⟩ ∈
          baseNeighborhood dimension attachingMap}), OuterCellSpace dimension) := {
      toFun := fun z => ⟨z.1,
        ⟨z.2.1, (cell_mem_baseNeighborhood_iff dimension attachingMap
          ⟨z.1, z.2.1⟩).mp z.2.2⟩⟩
      continuous_toFun := by
        apply continuous_sigma
        intro i
        let component : C({z : CellHomology.StandardDisk (dimension i) //
            attachmentCellCoprojection attachingMap (boundaryToCells dimension) ⟨i, z⟩ ∈
              baseNeighborhood dimension attachingMap}, OuterCell dimension i) := {
          toFun := fun z => ⟨z.1,
            (cell_mem_baseNeighborhood_iff dimension attachingMap ⟨i, z.1⟩).mp z.2⟩
          continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
        }
        exact continuous_sigmaMk.comp component.continuous
    }
    let component : C({z : CellSpace dimension //
        attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
          baseNeighborhood dimension attachingMap}, OuterCellSpace dimension) := {
      toFun := componentwise ∘ split
      continuous_toFun := componentwise.continuous.comp split.continuous
    }
    exact attachingMap.continuous.comp
      ((radialProjection dimension).continuous.comp component.continuous)⟩

noncomputable def preimageToBase
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(NeighborhoodPreimage dimension attachingMap, A) :=
  (preimageToBaseOnSplit dimension attachingMap).comp
    ⟨neighborhoodPreimageSplit dimension attachingMap,
      (neighborhoodPreimageSplit dimension attachingMap).continuous⟩

@[simp]
lemma preimageToBase_inl (attachingMap : C(BoundarySpace dimension, A))
    (x : A) (hx : attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x ∈
      baseNeighborhood dimension attachingMap) :
    preimageToBase dimension attachingMap ⟨.inl x, hx⟩ = x := rfl

@[simp]
lemma preimageToBase_inr (attachingMap : C(BoundarySpace dimension, A))
    (z : CellSpace dimension)
    (hz : attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
      baseNeighborhood dimension attachingMap) :
    preimageToBase dimension attachingMap ⟨.inr z, hz⟩ =
      attachingMap (radialProjection dimension
        ⟨z.1, ⟨z.2, (cell_mem_baseNeighborhood_iff dimension attachingMap z).mp hz⟩⟩) := rfl

lemma radialProjection_boundaryWithProof (_attachingMap : C(BoundarySpace dimension, A))
    (s : BoundarySpace dimension)
    (h : (2 : ℝ)⁻¹ < cellRadius dimension (boundaryToCells dimension s)) :
    radialProjection dimension
        ⟨(boundaryToCells dimension s).1,
          ⟨(boundaryToCells dimension s).2, h⟩⟩ = s := by
  have heq : (⟨(boundaryToCells dimension s).1,
      ⟨(boundaryToCells dimension s).2, h⟩⟩ : OuterCellSpace dimension) =
      boundaryToOuterCells dimension s := by
    apply Sigma.ext
    · rfl
    · exact HEq.rfl
  rw [heq, radialProjection_boundary]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma preimageToBase_factors
    (attachingMap : C(BoundarySpace dimension, A)) :
    Function.FactorsThrough (preimageToBase dimension attachingMap)
      ((baseNeighborhood dimension attachingMap).restrictPreimage
        (sumToAttachmentPushout attachingMap (boundaryToCells dimension))) := by
  intro x y hxy
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  have hxyUnderlying := congrArg Subtype.val hxy
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          rw [preimageToBase_inl, preimageToBase_inl]
          exact MorseFiniteModel.attachmentBaseCoprojection_injective attachingMap
            (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension).isEmbedding
            hxyUnderlying
      | inr y =>
          rw [preimageToBase_inl, preimageToBase_inr]
          obtain ⟨s, hs, ha⟩ := (MorseFiniteModel.attachmentCell_eq_base_iff
            attachingMap (boundaryToCells dimension)
            (boundaryToCells_isClosedEmbedding dimension).isEmbedding y x).mp
            hxyUnderlying.symm
          subst y
          rw [← ha]
          congr 1
          exact (radialProjection_boundary dimension s).symm
  | inr x =>
      cases y with
      | inl y =>
          rw [preimageToBase_inr, preimageToBase_inl]
          obtain ⟨s, hs, ha⟩ := (MorseFiniteModel.attachmentCell_eq_base_iff
            attachingMap (boundaryToCells dimension)
            (boundaryToCells_isClosedEmbedding dimension).isEmbedding x y).mp hxyUnderlying
          subst x
          rw [← ha]
          congr 1
          exact radialProjection_boundary dimension s
      | inr y =>
          rw [preimageToBase_inr, preimageToBase_inr]
          change attachmentCellCoprojection attachingMap (boundaryToCells dimension) x =
            attachmentCellCoprojection attachingMap (boundaryToCells dimension) y at hxyUnderlying
          have hxy' (hxrange : x ∉ Set.range (boundaryToCells dimension)) : x = y :=
            attachmentCell_eq_cell_of_not_boundary attachingMap
              (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension).injective
              (d := x) (d' := y) hxrange hxyUnderlying
          by_cases hxrange : x ∈ Set.range (boundaryToCells dimension)
          · obtain ⟨s, rfl⟩ := hxrange
            obtain ⟨s', hs', ha'⟩ :=
              (MorseFiniteModel.attachmentCell_eq_base_iff attachingMap
                (boundaryToCells dimension)
                (boundaryToCells_isClosedEmbedding dimension).isEmbedding y (attachingMap s)).mp
                (hxyUnderlying.symm.trans (ConcreteCategory.congr_hom
                  (pushout.condition (f := TopCat.ofHom attachingMap)
                    (g := TopCat.ofHom (boundaryToCells dimension))) s).symm)
            subst y
            change attachingMap (radialProjection dimension
                ⟨(boundaryToCells dimension s).1,
                  ⟨(boundaryToCells dimension s).2, _⟩⟩) =
              attachingMap (radialProjection dimension
                ⟨(boundaryToCells dimension s').1,
                  ⟨(boundaryToCells dimension s').2, _⟩⟩)
            rw [radialProjection_boundaryWithProof dimension attachingMap,
              radialProjection_boundaryWithProof dimension attachingMap]
            exact ha'.symm
          · have hxyCell : x = y := hxy' hxrange
            subst y
            rfl

noncomputable def neighborhoodQuotientMap
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(NeighborhoodPreimage dimension attachingMap,
      baseNeighborhood dimension attachingMap) where
  toFun := (baseNeighborhood dimension attachingMap).restrictPreimage
    (sumToAttachmentPushout attachingMap (boundaryToCells dimension))
  continuous_toFun := Continuous.subtype_mk
    ((sumToAttachmentPushout attachingMap
      (boundaryToCells dimension)).continuous.comp continuous_subtype_val) _

lemma neighborhoodQuotientMap_isQuotient
    (attachingMap : C(BoundarySpace dimension, A)) :
    Topology.IsQuotientMap (neighborhoodQuotientMap dimension attachingMap) :=
  (isQuotientMap_sumToAttachmentPushout attachingMap (boundaryToCells dimension))
    |>.restrictPreimage_isOpen (baseNeighborhood_isOpen dimension attachingMap)

noncomputable def neighborhoodToBase
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(baseNeighborhood dimension attachingMap, A) :=
  Topology.IsQuotientMap.lift
    (neighborhoodQuotientMap_isQuotient dimension attachingMap)
    (preimageToBase dimension attachingMap) (by
    change Function.FactorsThrough (preimageToBase dimension attachingMap)
      ((baseNeighborhood dimension attachingMap).restrictPreimage
        (sumToAttachmentPushout attachingMap (boundaryToCells dimension)))
    exact preimageToBase_factors dimension attachingMap)

lemma neighborhoodToBase_comp_quotient
    (attachingMap : C(BoundarySpace dimension, A)) :
    (neighborhoodToBase dimension attachingMap).comp
        (neighborhoodQuotientMap dimension attachingMap) =
      preimageToBase dimension attachingMap :=
  (neighborhoodQuotientMap_isQuotient dimension attachingMap).lift_comp _ _

@[simp]
lemma neighborhoodToBase_base (attachingMap : C(BoundarySpace dimension, A))
    (x : A) :
    neighborhoodToBase dimension attachingMap
      ⟨attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x,
        base_mem_baseNeighborhood dimension attachingMap x⟩ = x := by
  have h := DFunLike.congr_fun (neighborhoodToBase_comp_quotient dimension attachingMap)
    (⟨.inl x, base_mem_baseNeighborhood dimension attachingMap x⟩ :
      NeighborhoodPreimage dimension attachingMap)
  exact h

@[simp]
lemma neighborhoodToBase_cell (attachingMap : C(BoundarySpace dimension, A))
    (z : CellSpace dimension)
    (hz : attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
      baseNeighborhood dimension attachingMap) :
    neighborhoodToBase dimension attachingMap
      ⟨attachmentCellCoprojection attachingMap (boundaryToCells dimension) z, hz⟩ =
      attachingMap (radialProjection dimension
        ⟨z.1, ⟨z.2, (cell_mem_baseNeighborhood_iff dimension attachingMap z).mp hz⟩⟩) := by
  have h := DFunLike.congr_fun (neighborhoodToBase_comp_quotient dimension attachingMap)
    (⟨.inr z, hz⟩ : NeighborhoodPreimage dimension attachingMap)
  exact h

noncomputable def baseToNeighborhood
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(A, baseNeighborhood dimension attachingMap) where
  toFun x := ⟨attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x,
    base_mem_baseNeighborhood dimension attachingMap x⟩
  continuous_toFun := Continuous.subtype_mk
    (attachmentBaseCoprojection attachingMap (boundaryToCells dimension)).continuous _

@[simp]
lemma neighborhoodToBase_comp_baseToNeighborhood
    (attachingMap : C(BoundarySpace dimension, A)) :
    (neighborhoodToBase dimension attachingMap).comp
      (baseToNeighborhood dimension attachingMap) = ContinuousMap.id A := by
  ext x
  exact neighborhoodToBase_base dimension attachingMap x

noncomputable def preimageHomotopyLeft
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(UnitInterval ×
        {x : A // attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x ∈
          baseNeighborhood dimension attachingMap},
      baseNeighborhood dimension attachingMap) where
  toFun p := baseToNeighborhood dimension attachingMap p.2.1
  continuous_toFun := (baseToNeighborhood dimension attachingMap).continuous.comp
    (continuous_subtype_val.comp continuous_snd)

noncomputable def cellPreimageToOuter
    (attachingMap : C(BoundarySpace dimension, A)) :
    C({z : CellSpace dimension //
        attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
          baseNeighborhood dimension attachingMap}, OuterCellSpace dimension) where
  toFun z := ⟨z.1.1,
    ⟨z.1.2, (cell_mem_baseNeighborhood_iff dimension attachingMap z.1).mp z.2⟩⟩
  continuous_toFun := by
    let split := subtypeSigmaHomeomorph (fun z : CellSpace dimension =>
      attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
        baseNeighborhood dimension attachingMap)
    let componentwise : C((Σ i, {z : CellHomology.StandardDisk (dimension i) //
        attachmentCellCoprojection attachingMap (boundaryToCells dimension) ⟨i, z⟩ ∈
          baseNeighborhood dimension attachingMap}), OuterCellSpace dimension) := {
      toFun := fun z => ⟨z.1,
        ⟨z.2.1, (cell_mem_baseNeighborhood_iff dimension attachingMap
          ⟨z.1, z.2.1⟩).mp z.2.2⟩⟩
      continuous_toFun := by
        apply continuous_sigma
        intro i
        let component : C({z : CellHomology.StandardDisk (dimension i) //
            attachmentCellCoprojection attachingMap (boundaryToCells dimension) ⟨i, z⟩ ∈
              baseNeighborhood dimension attachingMap}, OuterCell dimension i) := {
          toFun := fun z => ⟨z.1,
            (cell_mem_baseNeighborhood_iff dimension attachingMap ⟨i, z.1⟩).mp z.2⟩
          continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
        }
        exact continuous_sigmaMk.comp component.continuous
    }
    exact componentwise.continuous.comp split.continuous

noncomputable def outerToNeighborhood
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(OuterCellSpace dimension, baseNeighborhood dimension attachingMap) where
  toFun z := ⟨attachmentCellCoprojection attachingMap (boundaryToCells dimension)
      (outerCellsToCells dimension z),
    (cell_mem_baseNeighborhood_iff dimension attachingMap
      (outerCellsToCells dimension z)).mpr z.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((attachmentCellCoprojection attachingMap
      (boundaryToCells dimension)).continuous.comp
        (outerCellsToCells dimension).continuous) _

noncomputable def preimageHomotopyRight
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(UnitInterval ×
        {z : CellSpace dimension //
          attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
            baseNeighborhood dimension attachingMap},
      baseNeighborhood dimension attachingMap) :=
  (outerToNeighborhood dimension attachingMap).comp
    ((radialHomotopy dimension).toContinuousMap.comp
      (ContinuousMap.prodMap (ContinuousMap.id UnitInterval)
        (cellPreimageToOuter dimension attachingMap)))

noncomputable def preimageHomotopyOnSplit
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(UnitInterval ×
        ({x : A // attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x ∈
            baseNeighborhood dimension attachingMap} ⊕
          {z : CellSpace dimension //
            attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
              baseNeighborhood dimension attachingMap}),
      baseNeighborhood dimension attachingMap) :=
  let distribute : C(UnitInterval × (_ ⊕ _),
      (UnitInterval × _) ⊕ (UnitInterval × _)) :=
    ⟨Homeomorph.prodSumDistrib,
      (Homeomorph.prodSumDistrib).continuous⟩
  let branches : C((UnitInterval × _) ⊕ (UnitInterval × _),
      baseNeighborhood dimension attachingMap) := {
    toFun := Sum.elim (preimageHomotopyLeft dimension attachingMap)
      (preimageHomotopyRight dimension attachingMap)
    continuous_toFun := continuous_sum_dom.mpr ⟨
      (preimageHomotopyLeft dimension attachingMap).continuous,
      (preimageHomotopyRight dimension attachingMap).continuous⟩
  }
  branches.comp distribute

noncomputable def preimageHomotopy
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(UnitInterval × NeighborhoodPreimage dimension attachingMap,
      baseNeighborhood dimension attachingMap) :=
  (preimageHomotopyOnSplit dimension attachingMap).comp
    (ContinuousMap.prodMap (ContinuousMap.id UnitInterval)
      ⟨neighborhoodPreimageSplit dimension attachingMap,
        (neighborhoodPreimageSplit dimension attachingMap).continuous⟩)

@[simp]
lemma preimageHomotopy_inl (attachingMap : C(BoundarySpace dimension, A))
    (t : UnitInterval) (x : A)
    (hx : attachmentBaseCoprojection attachingMap (boundaryToCells dimension) x ∈
      baseNeighborhood dimension attachingMap) :
    preimageHomotopy dimension attachingMap (t, ⟨.inl x, hx⟩) =
      baseToNeighborhood dimension attachingMap x := rfl

@[simp]
lemma preimageHomotopy_inr (attachingMap : C(BoundarySpace dimension, A))
    (t : UnitInterval) (z : CellSpace dimension)
    (hz : attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
      baseNeighborhood dimension attachingMap) :
    preimageHomotopy dimension attachingMap (t, ⟨.inr z, hz⟩) = (
      let outer : OuterCellSpace dimension := ⟨z.1,
        ⟨z.2, (cell_mem_baseNeighborhood_iff dimension attachingMap z).mp hz⟩⟩
      let deformed := radialHomotopy dimension (t, outer)
      ⟨attachmentCellCoprojection attachingMap (boundaryToCells dimension)
          (outerCellsToCells dimension deformed),
        (cell_mem_baseNeighborhood_iff dimension attachingMap
          (outerCellsToCells dimension deformed)).mpr deformed.2.2⟩) := rfl

lemma preimageHomotopy_boundaryCell
    (attachingMap : C(BoundarySpace dimension, A))
    (t : UnitInterval) (s : BoundarySpace dimension)
    (hs : attachmentCellCoprojection attachingMap (boundaryToCells dimension)
        (boundaryToCells dimension s) ∈ baseNeighborhood dimension attachingMap) :
    preimageHomotopy dimension attachingMap
        (t, ⟨.inr (boundaryToCells dimension s), hs⟩) =
      baseToNeighborhood dimension attachingMap (attachingMap s) := by
  rw [preimageHomotopy_inr]
  let outer : OuterCellSpace dimension :=
    ⟨(boundaryToCells dimension s).1,
      ⟨(boundaryToCells dimension s).2,
        (cell_mem_baseNeighborhood_iff dimension attachingMap
          (boundaryToCells dimension s)).mp hs⟩⟩
  have houter : outer = boundaryToOuterCells dimension s := by
    apply Sigma.ext
    · rfl
    · exact HEq.rfl
  have hdeform : radialHomotopy dimension (t, outer) =
      boundaryToOuterCells dimension s := by
    rw [houter]
    exact radialHomotopy_boundary dimension (t, s)
  apply Subtype.ext
  change attachmentCellCoprojection attachingMap (boundaryToCells dimension)
      (outerCellsToCells dimension (radialHomotopy dimension (t, outer))) =
    attachmentBaseCoprojection attachingMap (boundaryToCells dimension) (attachingMap s)
  rw [hdeform]
  exact (ConcreteCategory.congr_hom
    (pushout.condition (f := TopCat.ofHom attachingMap)
      (g := TopCat.ofHom (boundaryToCells dimension))) s).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma preimageHomotopy_factors
    (attachingMap : C(BoundarySpace dimension, A)) (t : UnitInterval) :
    Function.FactorsThrough (fun z : NeighborhoodPreimage dimension attachingMap =>
      preimageHomotopy dimension attachingMap (t, z))
      (neighborhoodQuotientMap dimension attachingMap) := by
  intro x y hxy
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  have hxyUnderlying := congrArg Subtype.val hxy
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          change preimageHomotopy dimension attachingMap (t, ⟨.inl x, hx⟩) =
            preimageHomotopy dimension attachingMap (t, ⟨.inl y, hy⟩)
          rw [preimageHomotopy_inl, preimageHomotopy_inl]
          congr 2
          exact MorseFiniteModel.attachmentBaseCoprojection_injective attachingMap
            (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension).isEmbedding
            hxyUnderlying
      | inr y =>
          obtain ⟨s, hs, ha⟩ := (MorseFiniteModel.attachmentCell_eq_base_iff
            attachingMap (boundaryToCells dimension)
            (boundaryToCells_isClosedEmbedding dimension).isEmbedding y x).mp
            hxyUnderlying.symm
          subst y
          change preimageHomotopy dimension attachingMap (t, ⟨.inl x, hx⟩) =
            preimageHomotopy dimension attachingMap
              (t, ⟨.inr (boundaryToCells dimension s), hy⟩)
          rw [preimageHomotopy_inl, preimageHomotopy_boundaryCell]
          congr 2
          exact ha.symm
  | inr x =>
      cases y with
      | inl y =>
          obtain ⟨s, hs, ha⟩ := (MorseFiniteModel.attachmentCell_eq_base_iff
            attachingMap (boundaryToCells dimension)
            (boundaryToCells_isClosedEmbedding dimension).isEmbedding x y).mp hxyUnderlying
          subst x
          change preimageHomotopy dimension attachingMap
              (t, ⟨.inr (boundaryToCells dimension s), hx⟩) =
            preimageHomotopy dimension attachingMap (t, ⟨.inl y, hy⟩)
          rw [preimageHomotopy_boundaryCell, preimageHomotopy_inl]
          congr 2
      | inr y =>
          change attachmentCellCoprojection attachingMap (boundaryToCells dimension) x =
            attachmentCellCoprojection attachingMap (boundaryToCells dimension) y at hxyUnderlying
          by_cases hxrange : x ∈ Set.range (boundaryToCells dimension)
          · obtain ⟨s, rfl⟩ := hxrange
            obtain ⟨s', hs', ha'⟩ :=
              (MorseFiniteModel.attachmentCell_eq_base_iff attachingMap
                (boundaryToCells dimension)
                (boundaryToCells_isClosedEmbedding dimension).isEmbedding y (attachingMap s)).mp
                (hxyUnderlying.symm.trans (ConcreteCategory.congr_hom
                  (pushout.condition (f := TopCat.ofHom attachingMap)
                    (g := TopCat.ofHom (boundaryToCells dimension))) s).symm)
            subst y
            change preimageHomotopy dimension attachingMap
                (t, ⟨.inr (boundaryToCells dimension s), hx⟩) =
              preimageHomotopy dimension attachingMap
                (t, ⟨.inr (boundaryToCells dimension s'), hy⟩)
            rw [preimageHomotopy_boundaryCell, preimageHomotopy_boundaryCell]
            exact congrArg (baseToNeighborhood dimension attachingMap) ha'.symm
          · have hxyCell : x = y := attachmentCell_eq_cell_of_not_boundary attachingMap
              (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension).injective
              (d := x) (d' := y) hxrange hxyUnderlying
            subst y
            rfl

noncomputable def preimageHomotopyAt
    (attachingMap : C(BoundarySpace dimension, A)) (t : UnitInterval) :
    C(NeighborhoodPreimage dimension attachingMap,
      baseNeighborhood dimension attachingMap) where
  toFun z := preimageHomotopy dimension attachingMap (t, z)
  continuous_toFun := (preimageHomotopy dimension attachingMap).continuous.comp
    (continuous_const.prodMk continuous_id)

noncomputable def neighborhoodHomotopyAt
    (attachingMap : C(BoundarySpace dimension, A)) (t : UnitInterval) :
    C(baseNeighborhood dimension attachingMap,
      baseNeighborhood dimension attachingMap) :=
  (neighborhoodQuotientMap_isQuotient dimension attachingMap).lift
    (preimageHomotopyAt dimension attachingMap t)
    (preimageHomotopy_factors dimension attachingMap t)

lemma neighborhoodHomotopyAt_comp_quotient
    (attachingMap : C(BoundarySpace dimension, A)) (t : UnitInterval) :
    (neighborhoodHomotopyAt dimension attachingMap t).comp
        (neighborhoodQuotientMap dimension attachingMap) =
      preimageHomotopyAt dimension attachingMap t :=
  (neighborhoodQuotientMap_isQuotient dimension attachingMap).lift_comp _ _

noncomputable def neighborhoodHomotopyFunction
    (attachingMap : C(BoundarySpace dimension, A)) :
    UnitInterval × baseNeighborhood dimension attachingMap →
      baseNeighborhood dimension attachingMap :=
  fun p => neighborhoodHomotopyAt dimension attachingMap p.1 p.2

lemma neighborhoodHomotopyFunction_continuous
    (attachingMap : C(BoundarySpace dimension, A)) :
    Continuous (neighborhoodHomotopyFunction dimension attachingMap) := by
  apply (neighborhoodQuotientMap_isQuotient dimension attachingMap).continuous_lift_prod_right
  have hfun : (fun p : UnitInterval × NeighborhoodPreimage dimension attachingMap =>
      neighborhoodHomotopyFunction dimension attachingMap
        (p.1, neighborhoodQuotientMap dimension attachingMap p.2)) =
      preimageHomotopy dimension attachingMap := by
    funext p
    exact DFunLike.congr_fun
      (neighborhoodHomotopyAt_comp_quotient dimension attachingMap p.1) p.2
  rw [hfun]
  exact (preimageHomotopy dimension attachingMap).continuous

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma preimageHomotopy_zero
    (attachingMap : C(BoundarySpace dimension, A))
    (z : NeighborhoodPreimage dimension attachingMap) :
    preimageHomotopy dimension attachingMap (0, z) =
      baseToNeighborhood dimension attachingMap
        (preimageToBase dimension attachingMap z) := by
  rcases z with ⟨z, hz⟩
  cases z with
  | inl x =>
      rw [preimageHomotopy_inl, preimageToBase_inl]
  | inr z =>
      rw [preimageHomotopy_inr, preimageToBase_inr]
      let outer : OuterCellSpace dimension := ⟨z.1,
        ⟨z.2, (cell_mem_baseNeighborhood_iff dimension attachingMap z).mp hz⟩⟩
      have hzero := (radialHomotopy dimension).map_zero_left outer
      change radialHomotopy dimension (0, outer) =
        boundaryToOuterCells dimension (radialProjection dimension outer) at hzero
      apply Subtype.ext
      change attachmentCellCoprojection attachingMap (boundaryToCells dimension)
          (outerCellsToCells dimension (radialHomotopy dimension (0, outer))) =
        attachmentBaseCoprojection attachingMap (boundaryToCells dimension)
          (attachingMap (radialProjection dimension outer))
      rw [hzero]
      exact (ConcreteCategory.congr_hom
        (pushout.condition (f := TopCat.ofHom attachingMap)
          (g := TopCat.ofHom (boundaryToCells dimension)))
            (radialProjection dimension outer)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma preimageHomotopy_one
    (attachingMap : C(BoundarySpace dimension, A))
    (z : NeighborhoodPreimage dimension attachingMap) :
    preimageHomotopy dimension attachingMap (1, z) =
      neighborhoodQuotientMap dimension attachingMap z := by
  rcases z with ⟨z, hz⟩
  cases z with
  | inl x =>
      rw [preimageHomotopy_inl]
      rfl
  | inr z =>
      rw [preimageHomotopy_inr]
      let outer : OuterCellSpace dimension := ⟨z.1,
        ⟨z.2, (cell_mem_baseNeighborhood_iff dimension attachingMap z).mp hz⟩⟩
      have hone := (radialHomotopy dimension).map_one_left outer
      change radialHomotopy dimension (1, outer) = outer at hone
      apply Subtype.ext
      change attachmentCellCoprojection attachingMap (boundaryToCells dimension)
          (outerCellsToCells dimension (radialHomotopy dimension (1, outer))) =
        attachmentCellCoprojection attachingMap (boundaryToCells dimension) z
      rw [hone]
      rfl

noncomputable def neighborhoodHomotopy
    (attachingMap : C(BoundarySpace dimension, A)) :
    ContinuousMap.Homotopy
      ((baseToNeighborhood dimension attachingMap).comp
        (neighborhoodToBase dimension attachingMap))
      (ContinuousMap.id (baseNeighborhood dimension attachingMap)) where
  toFun := neighborhoodHomotopyFunction dimension attachingMap
  continuous_toFun := neighborhoodHomotopyFunction_continuous dimension attachingMap
  map_zero_left := by
    intro z
    obtain ⟨r, rfl⟩ :=
      (neighborhoodQuotientMap_isQuotient dimension attachingMap).surjective z
    rw [show neighborhoodHomotopyFunction dimension attachingMap
        (0, neighborhoodQuotientMap dimension attachingMap r) =
      preimageHomotopy dimension attachingMap (0, r) by
        exact DFunLike.congr_fun
          (neighborhoodHomotopyAt_comp_quotient dimension attachingMap 0) r]
    rw [preimageHomotopy_zero]
    exact congrArg (baseToNeighborhood dimension attachingMap)
      (DFunLike.congr_fun
        (neighborhoodToBase_comp_quotient dimension attachingMap) r).symm
  map_one_left := by
    intro z
    obtain ⟨r, rfl⟩ :=
      (neighborhoodQuotientMap_isQuotient dimension attachingMap).surjective z
    rw [show neighborhoodHomotopyFunction dimension attachingMap
        (1, neighborhoodQuotientMap dimension attachingMap r) =
      preimageHomotopy dimension attachingMap (1, r) by
        exact DFunLike.congr_fun
          (neighborhoodHomotopyAt_comp_quotient dimension attachingMap 1) r]
    rw [preimageHomotopy_one]
    rfl

noncomputable def baseNeighborhoodHomotopyEquiv
    (attachingMap : C(BoundarySpace dimension, A)) :
    A ≃ₕ baseNeighborhood dimension attachingMap where
  toFun := baseToNeighborhood dimension attachingMap
  invFun := neighborhoodToBase dimension attachingMap
  left_inv := ⟨by
    rw [neighborhoodToBase_comp_baseToNeighborhood]
    exact ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨neighborhoodHomotopy dimension attachingMap⟩

end StandardAttachment

end

end Submission.SingularExcision
