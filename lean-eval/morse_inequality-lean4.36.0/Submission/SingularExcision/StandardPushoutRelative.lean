import Submission.SingularExcision.StandardPushout

namespace Submission
namespace SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Submission.RelativeSingular
open MorseModel MorseFiniteModel
open scoped Topology ContinuousMap

namespace StandardAttachment

variable {ι A : Type} [TopologicalSpace A] (dimension : ι → ℕ)

abbrev CellComplement (attachingMap : C(BoundarySpace dimension, A)) :=
  AttachmentCellComplement attachingMap (boundaryToCells dimension)

abbrev BaseComplement (attachingMap : C(BoundarySpace dimension, A)) :=
  AttachmentBaseComplement attachingMap (boundaryToCells dimension)

abbrev OuterCellComplement (attachingMap : C(BoundarySpace dimension, A)) :=
  {z : CellComplement dimension attachingMap //
    (attachmentCellComplementMap attachingMap (boundaryToCells dimension) z).1 ∈
      baseNeighborhood dimension attachingMap}

lemma cellRadius_le_one (z : CellSpace dimension) : cellRadius dimension z ≤ 1 := by
  change ‖z.2.1‖ ≤ 1
  have hz := z.2.property
  change dist z.2.1 0 ≤ 1 at hz
  simpa [dist_zero_right] using hz

lemma cell_eq_boundary_of_radius_eq_one (z : CellSpace dimension)
    (hz : cellRadius dimension z = 1) :
    z ∈ Set.range (boundaryToCells dimension) := by
  refine ⟨⟨z.1, ⟨z.2.1, ?_⟩⟩, ?_⟩
  · change dist z.2.1 0 = 1
    change ‖z.2.1‖ = 1 at hz
    simpa [dist_zero_right] using hz
  · rfl

lemma cellRadius_lt_one_of_mem_complement
    (attachingMap : C(BoundarySpace dimension, A))
    (z : CellComplement dimension attachingMap) :
    cellRadius dimension z.1 < 1 := by
  apply lt_of_le_of_ne (cellRadius_le_one dimension z.1)
  intro hz
  apply z.2
  obtain ⟨s, hs⟩ := cell_eq_boundary_of_radius_eq_one dimension z.1 hz
  refine ⟨attachingMap s, ?_⟩
  calc
    attachmentBaseCoprojection attachingMap (boundaryToCells dimension)
        (attachingMap s) =
      attachmentCellCoprojection attachingMap (boundaryToCells dimension)
        (boundaryToCells dimension s) :=
      ConcreteCategory.congr_hom
        (pushout.condition (f := TopCat.ofHom attachingMap)
          (g := TopCat.ofHom (boundaryToCells dimension))) s
    _ = attachmentCellCoprojection attachingMap (boundaryToCells dimension) z.1 :=
      congrArg _ hs

lemma cell_mem_complement_of_radius_lt_one
    (attachingMap : C(BoundarySpace dimension, A))
    (z : CellSpace dimension) (hz : cellRadius dimension z < 1) :
    attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∉
      attachmentBaseImage attachingMap (boundaryToCells dimension) := by
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, -⟩ :=
    (attachmentCell_eq_base_iff attachingMap (boundaryToCells dimension)
      (boundaryToCells_isClosedEmbedding dimension).isEmbedding z x).mp hx.symm
  have hr := cellRadius_boundary dimension s
  rw [hs] at hr
  linarith

lemma outerCellComplement_radius_lower
    (attachingMap : C(BoundarySpace dimension, A))
    (z : OuterCellComplement dimension attachingMap) :
    (2 : ℝ)⁻¹ < cellRadius dimension z.1.1 := by
  exact (cell_mem_baseNeighborhood_iff dimension attachingMap z.1.1).mp z.2

private def scaleFactor : ℝ := (3 : ℝ) / 4

private lemma scaleFactor_pos : 0 < scaleFactor := by
  norm_num [scaleFactor]

private lemma scaleFactor_lt_one : scaleFactor < 1 := by
  norm_num [scaleFactor]

private lemma one_half_lt_scaleFactor : (2 : ℝ)⁻¹ < scaleFactor := by
  norm_num [scaleFactor]

private lemma one_half_lt_scaleConvex (t : UnitInterval) {r : ℝ}
    (hr : (2 : ℝ)⁻¹ < r) :
    (2 : ℝ)⁻¹ < (1 - (t : ℝ)) * scaleFactor + t * r := by
  have htcompl : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hsnonneg : 0 ≤ scaleFactor - (2 : ℝ)⁻¹ :=
    (sub_pos.mpr one_half_lt_scaleFactor).le
  have hrnonneg : 0 ≤ r - (2 : ℝ)⁻¹ := (sub_pos.mpr hr).le
  have hpositive : 0 <
      (1 - (t : ℝ)) * (scaleFactor - (2 : ℝ)⁻¹) +
        t * (r - (2 : ℝ)⁻¹) := by
    by_cases ht : (t : ℝ) = 0
    · simp [ht, one_half_lt_scaleFactor]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg htcompl hsnonneg)
        (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht)) (sub_pos.mpr hr))
  nlinarith

private lemma scaleConvex_lt_one (t : UnitInterval) {r : ℝ} (hr : r < 1) :
    (1 - (t : ℝ)) * scaleFactor + t * r < 1 := by
  have htcompl : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hsnonneg : 0 ≤ 1 - scaleFactor := (sub_pos.mpr scaleFactor_lt_one).le
  have hrnonneg : 0 ≤ 1 - r := (sub_pos.mpr hr).le
  have hpositive : 0 <
      (1 - (t : ℝ)) * (1 - scaleFactor) + t * (1 - r) := by
    by_cases ht : (t : ℝ) = 0
    · simp [ht, scaleFactor_lt_one]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg htcompl hsnonneg)
        (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht)) (sub_pos.mpr hr))
  nlinarith

noncomputable def scaleCellPoint (z : CellSpace dimension) : CellSpace dimension :=
  ⟨z.1, ⟨scaleFactor • z.2.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos scaleFactor_pos]
    have hz := cellRadius_le_one dimension z
    change ‖z.2.1‖ ≤ 1 at hz
    nlinarith [scaleFactor_pos, scaleFactor_lt_one]⟩⟩

lemma scaleCellPoint_radius (z : CellSpace dimension) :
    cellRadius dimension (scaleCellPoint dimension z) =
      scaleFactor * cellRadius dimension z := by
  change ‖scaleFactor • z.2.1‖ = scaleFactor * ‖z.2.1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos scaleFactor_pos]

noncomputable def cellsToComplement
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(CellSpace dimension, CellComplement dimension attachingMap) where
  toFun z := ⟨scaleCellPoint dimension z,
    cell_mem_complement_of_radius_lt_one dimension attachingMap _ (by
      rw [scaleCellPoint_radius]
      have hz := cellRadius_le_one dimension z
      nlinarith [scaleFactor_pos, scaleFactor_lt_one])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_sigma
    intro i
    let component : C(CellHomology.StandardDisk (dimension i),
        CellHomology.StandardDisk (dimension i)) := {
      toFun := fun z => ⟨scaleFactor • z.1, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos scaleFactor_pos]
        have hz := z.property
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        nlinarith [scaleFactor_pos, scaleFactor_lt_one]
      ⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const_smul scaleFactor).comp continuous_subtype_val) (fun z => by
          change scaleFactor • z.1 ∈ Metric.closedBall 0 1
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos scaleFactor_pos]
          have hz := z.property
          change dist z.1 0 ≤ 1 at hz
          rw [dist_zero_right] at hz
          nlinarith [scaleFactor_pos, scaleFactor_lt_one])
    }
    exact continuous_sigmaMk.comp component.continuous

noncomputable def boundaryToOuterComplement
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(BoundarySpace dimension, OuterCellComplement dimension attachingMap) where
  toFun z := ⟨cellsToComplement dimension attachingMap
      (boundaryToCells dimension z), by
    change attachmentCellCoprojection attachingMap (boundaryToCells dimension)
        (scaleCellPoint dimension (boundaryToCells dimension z)) ∈
      baseNeighborhood dimension attachingMap
    rw [cell_mem_baseNeighborhood_iff, scaleCellPoint_radius,
      cellRadius_boundary]
    norm_num [scaleFactor]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (cellsToComplement dimension attachingMap).continuous.comp
      (boundaryToCells dimension).continuous

noncomputable def scaleHomotopyPoint
    (t : UnitInterval) (z : CellSpace dimension) : CellSpace dimension :=
  ⟨z.1, ⟨(((1 - (t : ℝ)) * scaleFactor + t) • z.2.1), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hfactor_nonneg : 0 ≤ (1 - (t : ℝ)) * scaleFactor + t :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) scaleFactor_pos.le) t.2.1
    rw [abs_of_nonneg hfactor_nonneg]
    have hz := cellRadius_le_one dimension z
    change ‖z.2.1‖ ≤ 1 at hz
    nlinarith [t.2.1, t.2.2, scaleFactor_pos, scaleFactor_lt_one]⟩⟩

noncomputable def scaleHomotopyRearrange :
    C(UnitInterval × CellSpace dimension,
      Σ i, CellHomology.StandardDisk (dimension i) × UnitInterval) :=
  ⟨_, (Homeomorph.sigmaProdDistrib
    (X := fun i => CellHomology.StandardDisk (dimension i))
    (Y := UnitInterval)).continuous.comp
      (ContinuousMap.prodSwap : C(UnitInterval × CellSpace dimension,
        CellSpace dimension × UnitInterval)).continuous⟩

noncomputable def scaleHomotopyAssemble :
    C(Σ i, CellHomology.StandardDisk (dimension i) × UnitInterval,
      CellSpace dimension) where
  toFun z := scaleHomotopyPoint dimension z.2.2 ⟨z.1, z.2.1⟩
  continuous_toFun := by
    apply continuous_sigma
    intro i
    let component : C(CellHomology.StandardDisk (dimension i) × UnitInterval,
        CellHomology.StandardDisk (dimension i)) := {
      toFun := fun p =>
        ⟨(((1 - (p.2 : ℝ)) * scaleFactor + p.2) • p.1.1),
          (scaleHomotopyPoint dimension p.2 ⟨i, p.1⟩).2.property⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        let time : Continuous fun p : CellHomology.StandardDisk (dimension i) ×
            UnitInterval => (p.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        let vector : Continuous fun p : CellHomology.StandardDisk (dimension i) ×
            UnitInterval => p.1.1 :=
          continuous_subtype_val.comp continuous_fst
        exact (((continuous_const.sub time).mul continuous_const).add time).smul vector
    }
    exact continuous_sigmaMk.comp component.continuous

noncomputable def scaleHomotopyMap :
    C(UnitInterval × CellSpace dimension, CellSpace dimension) :=
  (scaleHomotopyAssemble dimension).comp (scaleHomotopyRearrange dimension)

@[simp]
lemma scaleHomotopyMap_apply (t : UnitInterval) (z : CellSpace dimension) :
    scaleHomotopyMap dimension (t, z) = scaleHomotopyPoint dimension t z :=
  rfl

noncomputable def scaleHomotopy : ContinuousMap.Homotopy
    (ContinuousMap.mk (scaleCellPoint dimension) (by
      convert (scaleHomotopyMap dimension).continuous.comp
        ((continuous_const : Continuous fun _ : CellSpace dimension =>
          (0 : UnitInterval)).prodMk continuous_id) using 1
      funext z
      change scaleCellPoint dimension z =
        scaleHomotopyMap dimension ((0 : UnitInterval), z)
      rw [scaleHomotopyMap_apply]
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Subtype.ext
        simp [scaleHomotopyPoint, scaleCellPoint, scaleFactor]))
    (ContinuousMap.id (CellSpace dimension)) where
  toFun := scaleHomotopyMap dimension
  continuous_toFun := (scaleHomotopyMap dimension).continuous
  map_zero_left := by
    intro z
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      simp [scaleHomotopyPoint, scaleCellPoint, scaleFactor]
  map_one_left := by
    intro z
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      simp [scaleHomotopyPoint]

lemma scaleHomotopyPoint_radius
    (t : UnitInterval) (z : CellSpace dimension) :
    cellRadius dimension (scaleHomotopyPoint dimension t z) =
      ((1 - (t : ℝ)) * scaleFactor + t) * cellRadius dimension z := by
  change ‖((1 - (t : ℝ)) * scaleFactor + t) • z.2.1‖ =
    ((1 - (t : ℝ)) * scaleFactor + t) * ‖z.2.1‖
  rw [norm_smul, Real.norm_eq_abs]
  congr 1
  exact abs_of_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) scaleFactor_pos.le) t.2.1)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def complementScaleHomotopy
    (attachingMap : C(BoundarySpace dimension, A)) : ContinuousMap.Homotopy
    ((cellsToComplement dimension attachingMap).comp
      ⟨Subtype.val, continuous_subtype_val⟩)
    (ContinuousMap.id (CellComplement dimension attachingMap)) where
  toFun := fun p => ⟨scaleHomotopyPoint dimension p.1 p.2.1,
      cell_mem_complement_of_radius_lt_one dimension attachingMap _ (by
        rw [scaleHomotopyPoint_radius]
        have hz := cellRadius_lt_one_of_mem_complement dimension attachingMap p.2
        have hfactor_nonneg : 0 ≤
            (1 - (p.1 : ℝ)) * scaleFactor + p.1 :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) scaleFactor_pos.le) p.1.2.1
        have hfactor_le : (1 - (p.1 : ℝ)) * scaleFactor + p.1 ≤ 1 := by
          nlinarith [p.1.2.1, p.1.2.2, scaleFactor_pos, scaleFactor_lt_one]
        have hrnonneg : 0 ≤ cellRadius dimension p.2.1 := by
          change 0 ≤ ‖p.2.1.2.1‖
          exact norm_nonneg _
        nlinarith)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (scaleHomotopyMap dimension).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left := by
    intro z
    apply Subtype.ext
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      simp [scaleHomotopyPoint, cellsToComplement, scaleCellPoint, scaleFactor]
  map_one_left := by
    intro z
    apply Subtype.ext
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      simp [scaleHomotopyPoint]

noncomputable def cellsComplementHomotopyEquiv
    (attachingMap : C(BoundarySpace dimension, A)) :
    CellSpace dimension ≃ₕ CellComplement dimension attachingMap where
  toFun := cellsToComplement dimension attachingMap
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ⟨scaleHomotopy dimension⟩
  right_inv := ⟨complementScaleHomotopy dimension attachingMap⟩

private def outerCellPredicate
    (attachingMap : C(BoundarySpace dimension, A)) (z : CellSpace dimension) : Prop :=
  attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∉
      attachmentBaseImage attachingMap (boundaryToCells dimension) ∧
    attachmentCellCoprojection attachingMap (boundaryToCells dimension) z ∈
      baseNeighborhood dimension attachingMap

private noncomputable def outerCellComplementFlatten
    (attachingMap : C(BoundarySpace dimension, A)) :
    OuterCellComplement dimension attachingMap ≃ₜ
      {z : CellSpace dimension // outerCellPredicate dimension attachingMap z} where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk continuous_subtype_val _) _

private noncomputable def outerCellComponentsToOuterCells
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(Σ i, {z : CellHomology.StandardDisk (dimension i) //
        outerCellPredicate dimension attachingMap ⟨i, z⟩},
      OuterCellSpace dimension) where
  toFun z := ⟨z.1, ⟨z.2.1, by
    exact (cell_mem_baseNeighborhood_iff dimension attachingMap
      ⟨z.1, z.2.1⟩).mp z.2.2.2⟩⟩
  continuous_toFun := by
    apply continuous_sigma
    intro i
    let component : C({z : CellHomology.StandardDisk (dimension i) //
        outerCellPredicate dimension attachingMap ⟨i, z⟩},
        OuterCell dimension i) := {
      toFun := fun z => ⟨z.1,
        (cell_mem_baseNeighborhood_iff dimension attachingMap ⟨i, z.1⟩).mp z.2.2⟩
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
    }
    exact continuous_sigmaMk.comp component.continuous

noncomputable def outerComplementToOuterCells
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(OuterCellComplement dimension attachingMap, OuterCellSpace dimension) :=
  (outerCellComponentsToOuterCells dimension attachingMap).comp
    ⟨fun z => subtypeSigmaHomeomorph (outerCellPredicate dimension attachingMap)
        (outerCellComplementFlatten dimension attachingMap z),
      (subtypeSigmaHomeomorph
        (outerCellPredicate dimension attachingMap)).continuous.comp
          (outerCellComplementFlatten dimension attachingMap).continuous⟩

@[simp]
lemma outerComplementToOuterCells_apply
    (attachingMap : C(BoundarySpace dimension, A))
    (z : OuterCellComplement dimension attachingMap) :
    outerComplementToOuterCells dimension attachingMap z =
      ⟨z.1.1.1, ⟨z.1.1.2,
        outerCellComplement_radius_lower dimension attachingMap z⟩⟩ :=
  by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      rfl

lemma outerComplementToOuterCells_cell
    (attachingMap : C(BoundarySpace dimension, A))
    (z : OuterCellComplement dimension attachingMap) :
    outerCellsToCells dimension
        (outerComplementToOuterCells dimension attachingMap z) = z.1.1 := by
  rw [outerComplementToOuterCells_apply]
  rfl

noncomputable def outerComplementToBoundary
    (attachingMap : C(BoundarySpace dimension, A)) :
    C(OuterCellComplement dimension attachingMap, BoundarySpace dimension) :=
  (radialProjection dimension).comp
    (outerComplementToOuterCells dimension attachingMap)

lemma outerComplementToBoundary_leftInverse
    (attachingMap : C(BoundarySpace dimension, A))
    (z : BoundarySpace dimension) :
    outerComplementToBoundary dimension attachingMap
        (boundaryToOuterComplement dimension attachingMap z) = z := by
  rcases z with ⟨i, z⟩
  change radialProjection dimension
      (outerComplementToOuterCells dimension attachingMap
        (boundaryToOuterComplement dimension attachingMap ⟨i, z⟩)) = ⟨i, z⟩
  rw [show outerComplementToOuterCells dimension attachingMap
      (boundaryToOuterComplement dimension attachingMap ⟨i, z⟩) =
      ⟨i, ⟨(scaleCellPoint dimension
        (boundaryToCells dimension ⟨i, z⟩)).2, by
          exact outerCellComplement_radius_lower dimension attachingMap
            (boundaryToOuterComplement dimension attachingMap ⟨i, z⟩)⟩⟩ by
    rw [outerComplementToOuterCells_apply]
    rfl]
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Subtype.ext
    change ‖scaleFactor • z.1‖⁻¹ • (scaleFactor • z.1) = z.1
    have hz : ‖z.1‖ = 1 := by
      have hz' := z.property
      change dist z.1 0 = 1 at hz'
      rw [dist_zero_right] at hz'
      exact hz'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos scaleFactor_pos, hz,
      mul_one, inv_smul_smul₀ scaleFactor_pos.ne']

noncomputable def scaledRadialHomotopyPoint
    (t : UnitInterval) (z : OuterCellSpace dimension) : CellSpace dimension :=
  ⟨z.1, ⟨(((1 - (t : ℝ)) * scaleFactor * ‖z.2.1.1‖⁻¹ + t) • z.2.1.1), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hr : 0 < ‖z.2.1.1‖ := lt_trans (by norm_num) z.2.2
    have hfactor : 0 ≤
        (1 - (t : ℝ)) * scaleFactor * ‖z.2.1.1‖⁻¹ + t :=
      add_nonneg (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr t.2.2) scaleFactor_pos.le)
          (inv_nonneg.mpr (norm_nonneg _))) t.2.1
    rw [abs_of_nonneg hfactor, add_mul, mul_assoc, mul_assoc,
      inv_mul_cancel₀ hr.ne', mul_one]
    have hz := z.2.1.property
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    nlinarith [t.2.1, t.2.2, scaleFactor_pos, scaleFactor_lt_one]⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma scaledRadialHomotopyPoint_zero (z : OuterCellSpace dimension) :
    scaledRadialHomotopyPoint dimension 0 z =
      scaleCellPoint dimension
        (boundaryToCells dimension (radialProjection dimension z)) := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Subtype.ext
    have hrhs :
        (scaleCellPoint dimension
          (boundaryToCells dimension (radialProjection dimension z))).2.1 =
            scaleFactor • (‖z.2.1.1‖⁻¹ • z.2.1.1) := rfl
    have hlhs : (scaledRadialHomotopyPoint dimension 0 z).2.1 =
        scaleFactor • (‖z.2.1.1‖⁻¹ • z.2.1.1) := by
      calc
        (scaledRadialHomotopyPoint dimension 0 z).2.1 =
            (scaleFactor * ‖z.2.1.1‖⁻¹) • z.2.1.1 := by
          simp [scaledRadialHomotopyPoint]
        _ = scaleFactor • (‖z.2.1.1‖⁻¹ • z.2.1.1) := by
          rw [mul_smul]
    exact hlhs.trans hrhs.symm

lemma scaledRadialHomotopyPoint_one (z : OuterCellSpace dimension) :
    scaledRadialHomotopyPoint dimension 1 z = outerCellsToCells dimension z := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Subtype.ext
    dsimp only [scaledRadialHomotopyPoint, outerCellsToCells]
    simp

lemma scaledRadialHomotopyPoint_radius
    (t : UnitInterval) (z : OuterCellSpace dimension) :
    cellRadius dimension (scaledRadialHomotopyPoint dimension t z) =
      (1 - (t : ℝ)) * scaleFactor + t * ‖z.2.1.1‖ := by
  have hr : 0 < ‖z.2.1.1‖ := lt_trans (by norm_num) z.2.2
  have hfactor : 0 ≤
      (1 - (t : ℝ)) * scaleFactor * ‖z.2.1.1‖⁻¹ + t :=
    add_nonneg (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr t.2.2) scaleFactor_pos.le)
        (inv_nonneg.mpr (norm_nonneg _))) t.2.1
  change ‖((1 - (t : ℝ)) * scaleFactor * ‖z.2.1.1‖⁻¹ + t) • z.2.1.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfactor, add_mul,
    mul_assoc, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

lemma scaledRadialHomotopyPoint_mem_outer
    (t : UnitInterval) (z : OuterCellSpace dimension) :
    (2 : ℝ)⁻¹ < cellRadius dimension
      (scaledRadialHomotopyPoint dimension t z) := by
  rw [scaledRadialHomotopyPoint_radius]
  have hz := z.2.2
  change (2 : ℝ)⁻¹ < ‖z.2.1.1‖ at hz
  exact one_half_lt_scaleConvex t hz

noncomputable def scaledRadialHomotopyRearrange :
    C(UnitInterval × OuterCellSpace dimension,
      Σ i, OuterCell dimension i × UnitInterval) :=
  ⟨_, (Homeomorph.sigmaProdDistrib (X := fun i => OuterCell dimension i)
    (Y := UnitInterval)).continuous.comp
      (ContinuousMap.prodSwap : C(UnitInterval × OuterCellSpace dimension,
        OuterCellSpace dimension × UnitInterval)).continuous⟩

noncomputable def scaledRadialHomotopyAssemble :
    C(Σ i, OuterCell dimension i × UnitInterval, OuterCellSpace dimension) where
  toFun z :=
    let point := scaledRadialHomotopyPoint dimension z.2.2 ⟨z.1, z.2.1⟩
    ⟨z.1, ⟨point.2,
      scaledRadialHomotopyPoint_mem_outer dimension z.2.2 ⟨z.1, z.2.1⟩⟩⟩
  continuous_toFun := by
    apply continuous_sigma
    intro i
    let component : C(OuterCell dimension i × UnitInterval,
        OuterCell dimension i) := {
      toFun := fun p =>
        ⟨⟨(((1 - (p.2 : ℝ)) * scaleFactor * ‖p.1.1.1‖⁻¹ + p.2) • p.1.1.1),
          (scaledRadialHomotopyPoint dimension p.2 ⟨i, p.1⟩).2.property⟩,
        scaledRadialHomotopyPoint_mem_outer dimension p.2 ⟨i, p.1⟩⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        let time : Continuous fun p : OuterCell dimension i × UnitInterval =>
            (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
        let vector : Continuous fun p : OuterCell dimension i × UnitInterval =>
            p.1.1.1 := continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_fst)
        let radius : Continuous fun p : OuterCell dimension i × UnitInterval =>
            ‖p.1.1.1‖ := continuous_norm.comp vector
        exact (((((continuous_const.sub time).mul continuous_const).mul
          (radius.inv₀ (by
            intro p hp
            exact (ne_of_gt (lt_trans (by norm_num) p.1.2)) hp))).add time).smul vector)
    }
    exact continuous_sigmaMk.comp component.continuous

noncomputable def scaledRadialHomotopyMap :
    C(UnitInterval × OuterCellSpace dimension, OuterCellSpace dimension) :=
  (scaledRadialHomotopyAssemble dimension).comp
    (scaledRadialHomotopyRearrange dimension)

@[simp]
lemma scaledRadialHomotopyMap_apply
    (t : UnitInterval) (z : OuterCellSpace dimension) :
    scaledRadialHomotopyMap dimension (t, z) =
      ⟨z.1, ⟨(scaledRadialHomotopyPoint dimension t z).2,
        scaledRadialHomotopyPoint_mem_outer dimension t z⟩⟩ :=
  rfl

set_option maxHeartbeats 1600000 in
noncomputable def outerComplementRadialHomotopy
    (attachingMap : C(BoundarySpace dimension, A)) : ContinuousMap.Homotopy
    ((boundaryToOuterComplement dimension attachingMap).comp
      (outerComplementToBoundary dimension attachingMap))
    (ContinuousMap.id (OuterCellComplement dimension attachingMap)) where
  toFun := fun p =>
    let z := outerComplementToOuterCells dimension attachingMap p.2
    let point := scaledRadialHomotopyPoint dimension p.1 z
    ⟨⟨point,
      cell_mem_complement_of_radius_lt_one dimension attachingMap point (by
        rw [scaledRadialHomotopyPoint_radius]
        have hz := cellRadius_lt_one_of_mem_complement dimension attachingMap p.2.1
        change ‖p.2.1.1.2.1‖ < 1 at hz
        have hnorm : ‖z.2.1.1‖ = ‖p.2.1.1.2.1‖ := by
          dsimp only [z]
          exact congrArg (fun w : OuterCellSpace dimension => ‖w.2.1.1‖)
            (outerComplementToOuterCells_apply dimension attachingMap p.2)
        have hz' : ‖z.2.1.1‖ < 1 := by
          rw [hnorm]
          exact hz
        exact scaleConvex_lt_one p.1 hz')⟩,
      (cell_mem_baseNeighborhood_iff dimension attachingMap point).mpr
        (scaledRadialHomotopyPoint_mem_outer dimension p.1 z)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    convert (outerCellsToCells dimension).continuous.comp
      ((scaledRadialHomotopyMap dimension).continuous.comp
        (continuous_fst.prodMk
          ((outerComplementToOuterCells dimension attachingMap).continuous.comp continuous_snd))) using 1
    funext p
    rfl
  map_zero_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change scaledRadialHomotopyPoint dimension 0
        (outerComplementToOuterCells dimension attachingMap z) =
      scaleCellPoint dimension (boundaryToCells dimension
        (radialProjection dimension
          (outerComplementToOuterCells dimension attachingMap z)))
    exact scaledRadialHomotopyPoint_zero dimension _
  map_one_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change scaledRadialHomotopyPoint dimension 1
        (outerComplementToOuterCells dimension attachingMap z) = z.1.1
    rw [scaledRadialHomotopyPoint_one]
    exact outerComplementToOuterCells_cell dimension attachingMap z

noncomputable def boundaryOuterComplementHomotopyEquiv
    (attachingMap : C(BoundarySpace dimension, A)) :
    BoundarySpace dimension ≃ₕ OuterCellComplement dimension attachingMap where
  toFun := boundaryToOuterComplement dimension attachingMap
  invFun := outerComplementToBoundary dimension attachingMap
  left_inv := ⟨{
    toFun := fun p => p.2
    continuous_toFun := continuous_snd
    map_zero_left := fun z =>
      (outerComplementToBoundary_leftInverse dimension attachingMap z).symm
    map_one_left := fun _ => rfl
  }⟩
  right_inv := ⟨outerComplementRadialHomotopy dimension attachingMap⟩

noncomputable def cellsBaseComplementHomotopyEquiv
    (attachingMap : C(BoundarySpace dimension, A)) :
    CellSpace dimension ≃ₕ BaseComplement dimension attachingMap :=
  (cellsComplementHomotopyEquiv dimension attachingMap).trans
    (attachmentCellComplementHomeomorph attachingMap
      (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).toHomotopyEquiv

noncomputable def outerComplementIntersectionHomeomorph
    (attachingMap : C(BoundarySpace dimension, A)) :
    OuterCellComplement dimension attachingMap ≃ₜ
      (baseNeighborhood dimension attachingMap ∩
        (attachmentBaseImage attachingMap (boundaryToCells dimension))ᶜ :
          Set (Pushout dimension attachingMap)) where
  toFun z :=
    let e := attachmentCellComplementHomeomorph attachingMap
      (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)
    ⟨(e z.1).1, ⟨by
      rw [attachmentCellComplementHomeomorph_apply]
      exact z.2, (e z.1).2⟩⟩
  invFun y :=
    let e := attachmentCellComplementHomeomorph attachingMap
      (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)
    let z := e.symm ⟨y.1, y.2.2⟩
    ⟨z, by
      have heq : e z = (⟨y.1, y.2.2⟩ : BaseComplement dimension attachingMap) :=
        e.apply_symm_apply _
      have hval := congrArg Subtype.val heq
      rw [attachmentCellComplementHomeomorph_apply] at hval
      rw [hval]
      exact y.2.1⟩
  left_inv z := by
    apply Subtype.ext
    exact (attachmentCellComplementHomeomorph attachingMap
      (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).symm_apply_apply z.1
  right_inv y := by
    dsimp only
    apply Subtype.ext
    change ((attachmentCellComplementHomeomorph attachingMap
      (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension))
        ((attachmentCellComplementHomeomorph attachingMap
          (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).symm
            (⟨y.1, y.2.2⟩ : BaseComplement dimension attachingMap))).1 = y.1
    exact congrArg Subtype.val
      ((attachmentCellComplementHomeomorph attachingMap
        (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).apply_symm_apply
          (⟨y.1, y.2.2⟩ : BaseComplement dimension attachingMap))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      ((attachmentCellComplementHomeomorph attachingMap
        (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).continuous.comp
          continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (attachmentCellComplementHomeomorph attachingMap
      (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val (fun y => y.2.2))

noncomputable def boundaryIntersectionHomotopyEquiv
    (attachingMap : C(BoundarySpace dimension, A)) :
    BoundarySpace dimension ≃ₕ
      (baseNeighborhood dimension attachingMap ∩
        (attachmentBaseImage attachingMap (boundaryToCells dimension))ᶜ :
          Set (Pushout dimension attachingMap)) :=
  (boundaryOuterComplementHomotopyEquiv dimension attachingMap).trans
    (outerComplementIntersectionHomeomorph dimension attachingMap).toHomotopyEquiv

noncomputable def attachmentBasePair
    (attachingMap : C(BoundarySpace dimension, A)) : TopPair :=
  TopPair.of
    (TopCat.ofHom (attachmentBaseCoprojection attachingMap (boundaryToCells dimension)))
    (MorseFiniteModel.attachmentBaseCoprojection_isClosedEmbedding attachingMap
      (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).isEmbedding

noncomputable def baseToNeighborhoodPairMap
    (attachingMap : C(BoundarySpace dimension, A)) :
    attachmentBasePair dimension attachingMap ⟶
      binaryTargetTopPair (baseNeighborhood dimension attachingMap) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom (baseToNeighborhood dimension attachingMap)) (by
    ext x
    rfl)

noncomputable def standardCellsToExcisedPairMap
    (attachingMap : C(BoundarySpace dimension, A)) :
    sigmaTopPair (fun i => CellHomology.standardCellPair (dimension i)) ⟶
      binarySourceTopPair
        (baseNeighborhood dimension attachingMap)
        (attachmentBaseImage attachingMap (boundaryToCells dimension))ᶜ :=
  TopPair.ofHom
    (TopCat.ofHom (cellsBaseComplementHomotopyEquiv dimension attachingMap).toFun)
    (TopCat.ofHom (boundaryIntersectionHomotopyEquiv dimension attachingMap).toFun) (by
      ext z
      rfl)

noncomputable def baseNeighborhoodRelativeHomologyIso
    (attachingMap : C(BoundarySpace dimension, A)) (n : ℕ) :
    RelativeSingularHomology (attachmentBasePair dimension attachingMap) n ≅
      RelativeSingularHomology
        (binaryTargetTopPair (baseNeighborhood dimension attachingMap)) n := by
  let φ := baseToNeighborhoodPairMap dimension attachingMap
  let eSub := baseNeighborhoodHomotopyEquiv dimension attachingMap
  letI : QuasiIso (pairSubspaceChainMap φ) := by
    change QuasiIso (realSingularChainMap (TopCat.ofHom eSub.toFun))
    exact homotopyEquiv_pairChainMap_quasiIso eSub
  letI : QuasiIso (pairTotalChainMap φ) := by
    change QuasiIso (realSingularChainMap (TopCat.ofHom
      (ContinuousMap.HomotopyEquiv.refl (Pushout dimension attachingMap)).toFun))
    exact homotopyEquiv_pairChainMap_quasiIso
      (ContinuousMap.HomotopyEquiv.refl (Pushout dimension attachingMap))
  exact relativeHomologyIsoOfPairComponents φ n

noncomputable def standardCellsExcisedRelativeHomologyIso
    (attachingMap : C(BoundarySpace dimension, A)) (n : ℕ) :
    RelativeSingularHomology
        (sigmaTopPair (fun i => CellHomology.standardCellPair (dimension i))) n ≅
      RelativeSingularHomology
        (binarySourceTopPair
          (baseNeighborhood dimension attachingMap)
          (attachmentBaseImage attachingMap (boundaryToCells dimension))ᶜ) n := by
  let φ := standardCellsToExcisedPairMap dimension attachingMap
  let eSub := boundaryIntersectionHomotopyEquiv dimension attachingMap
  let eTotal := cellsBaseComplementHomotopyEquiv dimension attachingMap
  letI : QuasiIso (pairSubspaceChainMap φ) := by
    change QuasiIso (realSingularChainMap (TopCat.ofHom eSub.toFun))
    exact homotopyEquiv_pairChainMap_quasiIso eSub
  letI : QuasiIso (pairTotalChainMap φ) := by
    change QuasiIso (realSingularChainMap (TopCat.ofHom eTotal.toFun))
    exact homotopyEquiv_pairChainMap_quasiIso eTotal
  exact relativeHomologyIsoOfPairComponents φ n

noncomputable def standardPushoutRelativeHomologyIso
    (attachingMap : C(BoundarySpace dimension, A)) (n : ℕ) :
    RelativeSingularHomology (attachmentBasePair dimension attachingMap) n ≅
      RelativeSingularHomology
        (sigmaTopPair (fun i => CellHomology.standardCellPair (dimension i))) n :=
  baseNeighborhoodRelativeHomologyIso dimension attachingMap n ≪≫
    (closedSubsetRelativeHomologyIso
      (baseNeighborhood_isOpen dimension attachingMap)
      (MorseFiniteModel.attachmentBaseCoprojection_isClosedEmbedding attachingMap
        (boundaryToCells dimension) (boundaryToCells_isClosedEmbedding dimension)).isClosed_range
      (by
        rintro p ⟨x, rfl⟩
        exact base_mem_baseNeighborhood dimension attachingMap x) n).symm ≪≫
    (standardCellsExcisedRelativeHomologyIso dimension attachingMap n).symm

theorem standardPushoutRelativeHomology_finrank [Fintype ι]
    (attachingMap : C(BoundarySpace dimension, A)) (n : ℕ) :
    Module.finrank ℝ
        (RelativeSingularHomology (attachmentBasePair dimension attachingMap) n) =
      Fintype.card {i // dimension i = n} := by
  rw [(standardPushoutRelativeHomologyIso dimension attachingMap n).toLinearEquiv.finrank_eq]
  exact standardCellFamilyRelativeHomology_finrank_eq_card dimension n

end StandardAttachment

end
end SingularExcision
end Submission
