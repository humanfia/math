import Submission.SingularExcision.AttachmentTopology

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MorseModel
open scoped Topology

namespace StandardAttachment

variable {ι : Type} (dimension : ι → ℕ)

abbrev BoundarySpace :=
  Σ i, CellHomology.StandardSphere (dimension i)

abbrev CellSpace :=
  Σ i, CellHomology.StandardDisk (dimension i)

noncomputable def boundaryToCells : C(BoundarySpace dimension, CellSpace dimension) :=
  sigmaPairMap fun i => CellHomology.standardCellPair (dimension i)

noncomputable def cellRadius : C(CellSpace dimension, ℝ) where
  toFun z := ‖z.2.1‖
  continuous_toFun := continuous_sigma fun _ => continuous_norm.comp continuous_subtype_val

@[simp]
lemma cellRadius_boundary (z : BoundarySpace dimension) :
    cellRadius dimension (boundaryToCells dimension z) = 1 := by
  change ‖z.2.1‖ = 1
  have hz : dist z.2.1 0 = 1 := z.2.property
  rw [dist_zero_right] at hz
  exact hz

abbrev OuterCell (i : ι) :=
  {z : CellHomology.StandardDisk (dimension i) // (2 : ℝ)⁻¹ < ‖z.1‖}

abbrev OuterCellSpace :=
  Σ i, OuterCell dimension i

noncomputable def outerCellsToCells : C(OuterCellSpace dimension, CellSpace dimension) where
  toFun z := ⟨z.1, z.2.1⟩
  continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk.comp continuous_subtype_val

noncomputable def boundaryToOuterCells :
    C(BoundarySpace dimension, OuterCellSpace dimension) where
  toFun z := ⟨z.1, ⟨⟨z.2.1, Metric.sphere_subset_closedBall z.2.property⟩, by
    rw [show ‖z.2.1‖ = 1 by
      have hz : dist z.2.1 0 = 1 := z.2.property
      rw [dist_zero_right] at hz
      exact hz]
    norm_num⟩⟩
  continuous_toFun := by
    apply continuous_sigma
    intro i
    let component : C(CellHomology.StandardSphere (dimension i), OuterCell dimension i) := {
      toFun := fun z => ⟨⟨z.1, Metric.sphere_subset_closedBall z.property⟩, by
        rw [show ‖z.1‖ = 1 by
          have hz : dist z.1 0 = 1 := z.property
          rw [dist_zero_right] at hz
          exact hz]
        norm_num⟩
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val
          (fun z => Metric.sphere_subset_closedBall z.property))
        (fun z => by
          rw [show ‖z.1‖ = 1 by
            have hz : dist z.1 0 = 1 := z.property
            rw [dist_zero_right] at hz
            exact hz]
          norm_num)
    }
    exact continuous_sigmaMk.comp component.continuous

noncomputable def radialProjection :
    C(OuterCellSpace dimension, BoundarySpace dimension) where
  toFun z := ⟨z.1, ⟨‖z.2.1.1‖⁻¹ • z.2.1.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (norm_nonneg _)]
    have hnorm : ‖z.2.1.1‖ ≠ 0 := by
      have := z.2.2
      positivity
    exact inv_mul_cancel₀ hnorm⟩⟩
  continuous_toFun := by
    apply continuous_sigma
    intro i
    let component : C(OuterCell dimension i,
        CellHomology.StandardSphere (dimension i)) := {
      toFun := fun z => ⟨‖z.1.1‖⁻¹ • z.1.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_nonneg (norm_nonneg _)]
        exact inv_mul_cancel₀ (by have := z.2; positivity)⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_norm.comp
          (continuous_subtype_val.comp continuous_subtype_val)).inv₀ (by
          intro z hz
          exact (ne_of_gt (lt_trans (by norm_num) z.2)) hz)).smul
            (continuous_subtype_val.comp continuous_subtype_val))
        (fun z => by
          rw [Metric.mem_sphere, dist_zero_right]
          change ‖‖z.1.1‖⁻¹ • z.1.1‖ = 1
          rw [norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_nonneg (norm_nonneg _)]
          exact inv_mul_cancel₀ (ne_of_gt (lt_trans (by norm_num) z.2)))
    }
    exact continuous_sigmaMk.comp component.continuous

@[simp]
lemma radialProjection_boundary (z : BoundarySpace dimension) :
    radialProjection dimension (boundaryToOuterCells dimension z) = z := by
  rcases z with ⟨i, z⟩
  dsimp only [radialProjection, boundaryToOuterCells]
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Subtype.ext
    change ‖z.1‖⁻¹ • z.1 = z.1
    rw [show ‖z.1‖ = 1 by
      have hz : dist z.1 0 = 1 := z.property
      rw [dist_zero_right] at hz
      exact hz]
    simp

noncomputable def radialHomotopyPoint
    (t : UnitInterval) (z : OuterCellSpace dimension) : CellSpace dimension :=
  ⟨z.1, ⟨(((1 - (t : ℝ)) * ‖z.2.1.1‖⁻¹ + t) • z.2.1.1), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hr : 0 < ‖z.2.1.1‖ := lt_trans (by norm_num) z.2.2
    have hscale : 0 ≤ (1 - (t : ℝ)) * ‖z.2.1.1‖⁻¹ + t := by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (inv_nonneg.mpr (norm_nonneg _))) t.2.1
    rw [abs_of_nonneg hscale, add_mul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    have hzle := z.2.1.property
    rw [Metric.mem_closedBall, dist_zero_right] at hzle
    nlinarith [t.2.1, t.2.2]⟩⟩

lemma radialHomotopyPoint_mem_outer
    (t : UnitInterval) (z : OuterCellSpace dimension) :
    (2 : ℝ)⁻¹ < ‖(radialHomotopyPoint dimension t z).2.1‖ := by
  have hr : 0 < ‖z.2.1.1‖ := lt_trans (by norm_num) z.2.2
  have hscale : 0 ≤ (1 - (t : ℝ)) * ‖z.2.1.1‖⁻¹ + t := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (inv_nonneg.mpr (norm_nonneg _))) t.2.1
  change (2 : ℝ)⁻¹ < ‖(((1 - (t : ℝ)) * ‖z.2.1.1‖⁻¹ + t) • z.2.1.1)‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale, add_mul, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]
  by_cases ht : (t : ℝ) = 1
  · simpa [ht] using z.2.2
  · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
    have hmono : (t : ℝ) * (2 : ℝ)⁻¹ ≤ t * ‖z.2.1.1‖ :=
      mul_le_mul_of_nonneg_left z.2.2.le t.2.1
    norm_num at hmono ⊢
    nlinarith

noncomputable def radialHomotopyRearrange :
    C(UnitInterval × OuterCellSpace dimension,
      Σ i, OuterCell dimension i × UnitInterval) :=
  ⟨_, (Homeomorph.sigmaProdDistrib (X := fun i => OuterCell dimension i)
    (Y := UnitInterval)).continuous.comp
      (ContinuousMap.prodSwap : C(UnitInterval × OuterCellSpace dimension,
        OuterCellSpace dimension × UnitInterval)).continuous⟩

@[simp]
lemma radialHomotopyRearrange_apply (t : UnitInterval)
    (z : OuterCellSpace dimension) :
    radialHomotopyRearrange dimension (t, z) = ⟨z.1, (z.2, t)⟩ := rfl

noncomputable def radialHomotopyAssemble :
    C(Σ i, OuterCell dimension i × UnitInterval, OuterCellSpace dimension) where
  toFun z :=
    let point := radialHomotopyPoint dimension z.2.2 ⟨z.1, z.2.1⟩
    ⟨z.1, ⟨point.2,
      radialHomotopyPoint_mem_outer dimension z.2.2 ⟨z.1, z.2.1⟩⟩⟩
  continuous_toFun := by
    apply continuous_sigma
    intro i
    let component : C(OuterCell dimension i × UnitInterval, OuterCell dimension i) := {
      toFun := fun p =>
        ⟨⟨(((1 - (p.2 : ℝ)) * ‖p.1.1.1‖⁻¹ + p.2) • p.1.1.1),
          (radialHomotopyPoint dimension p.2 ⟨i, p.1⟩).2.property⟩,
        radialHomotopyPoint_mem_outer dimension p.2 ⟨i, p.1⟩⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        let time : Continuous fun p : OuterCell dimension i × UnitInterval => (p.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        let vector : Continuous fun p : OuterCell dimension i × UnitInterval => p.1.1.1 :=
          continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
        let radius : Continuous fun p : OuterCell dimension i × UnitInterval => ‖p.1.1.1‖ :=
          continuous_norm.comp vector
        exact (((continuous_const.sub time).mul (radius.inv₀ (by
          intro p hp
          exact (ne_of_gt (lt_trans (by norm_num) p.1.2)) hp))).add time).smul vector
    }
    exact continuous_sigmaMk.comp component.continuous

noncomputable def radialHomotopyMap :
    C(UnitInterval × OuterCellSpace dimension, OuterCellSpace dimension) :=
  (radialHomotopyAssemble dimension).comp (radialHomotopyRearrange dimension)

@[simp]
lemma radialHomotopyMap_apply (t : UnitInterval) (z : OuterCellSpace dimension) :
    radialHomotopyMap dimension (t, z) =
      radialHomotopyAssemble dimension ⟨z.1, (z.2, t)⟩ := rfl

noncomputable def radialHomotopy : ContinuousMap.Homotopy
    ((boundaryToOuterCells dimension).comp (radialProjection dimension))
    (ContinuousMap.id (OuterCellSpace dimension)) where
  toFun := radialHomotopyMap dimension
  continuous_toFun := (radialHomotopyMap dimension).continuous
  map_zero_left := by
    intro z
    rcases z with ⟨i, z⟩
    rw [radialHomotopyMap_apply]
    dsimp only [radialHomotopyAssemble, radialHomotopyPoint, radialProjection,
      boundaryToOuterCells, ContinuousMap.comp_apply]
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      change ((1 - (0 : ℝ)) * ‖z.1.1‖⁻¹ + 0) • z.1.1 =
        ‖z.1.1‖⁻¹ • z.1.1
      simp
  map_one_left := by
    intro z
    rcases z with ⟨i, z⟩
    rw [radialHomotopyMap_apply]
    dsimp only [radialHomotopyAssemble, radialHomotopyPoint,
      ContinuousMap.comp_apply]
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      change ((1 - (1 : ℝ)) * ‖z.1.1‖⁻¹ + 1) • z.1.1 = z.1.1
      simp

lemma radialHomotopy_boundary (p : UnitInterval × BoundarySpace dimension) :
    radialHomotopy dimension (p.1, boundaryToOuterCells dimension p.2) =
      boundaryToOuterCells dimension p.2 := by
  rcases p with ⟨t, i, z⟩
  change radialHomotopyMap dimension (t, boundaryToOuterCells dimension ⟨i, z⟩) = _
  rw [radialHomotopyMap_apply]
  dsimp only [radialHomotopyAssemble, radialHomotopyPoint, boundaryToOuterCells]
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Subtype.ext
    apply Subtype.ext
    change ((1 - (t : ℝ)) * ‖z.1‖⁻¹ + t) • z.1 = z.1
    rw [show ‖z.1‖ = 1 by
      have hz : dist z.1 0 = 1 := z.property
      rw [dist_zero_right] at hz
      exact hz]
    simp

end StandardAttachment

end

end Submission.SingularExcision
