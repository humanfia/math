import Submission.StripIdentity
import Submission.BridgeRecurrence

open Filter Topology

namespace Submission.StripLimits

open Submission.Helpers Submission.Strip Submission.StripIdentity Submission.BridgeRecurrence

noncomputable def alphaCoefficient : ℝ := Real.cos (3 * Real.pi / 8)
noncomputable def exitCoefficient : ℝ := Real.cos (Real.pi / 4)

noncomputable def infiniteArchPartition (width : ℕ) (x : ℝ) : ℝ :=
  ⨆ height : ℕ, finiteArchPartition width (height + 1) x

noncomputable def infiniteBridgePartition (width : ℕ) (x : ℝ) : ℝ :=
  ⨆ height : ℕ, finiteBridgePartition width (height + 1) x

noncomputable def infiniteExitPartition (width : ℕ) : ℝ :=
  (1 - alphaCoefficient * infiniteArchPartition width criticalFugacity -
    infiniteBridgePartition width criticalFugacity) / exitCoefficient

def physicalWidthIndex (physicalWidth : ℕ) : ℕ := physicalWidth - 1

noncomputable def physicalInfiniteArchPartition (physicalWidth : ℕ) (x : ℝ) : ℝ :=
  infiniteArchPartition (physicalWidthIndex physicalWidth) x

noncomputable def physicalInfiniteBridgePartition (physicalWidth : ℕ) (x : ℝ) : ℝ :=
  infiniteBridgePartition (physicalWidthIndex physicalWidth) x

noncomputable def physicalInfiniteExitPartition (physicalWidth : ℕ) : ℝ :=
  infiniteExitPartition (physicalWidthIndex physicalWidth)


theorem stripCellWidth_physicalWidthIndex {physicalWidth : ℕ}
    (physicalWidth_pos : 1 ≤ physicalWidth) :
    stripCellWidth (physicalWidthIndex physicalWidth) = physicalWidth := by
  simp [stripCellWidth, physicalWidthIndex]
  omega


theorem alphaCoefficient_pos : 0 < alphaCoefficient := by
  exact cos_three_pi_div_eight_pos


theorem exitCoefficient_pos : 0 < exitCoefficient := by
  exact cos_pi_div_four_pos


theorem critical_finite_strip_identity (width height : ℕ) (height_pos : 1 ≤ height) :
    1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
      finiteBridgePartition width height criticalFugacity +
      exitCoefficient * finiteExitPartition width height criticalFugacity := by
  simpa [alphaCoefficient, exitCoefficient] using
    finite_strip_identity width height height_pos


private theorem finiteIdentity (width : ℕ) : ∀ height : ℕ, 1 ≤ height →
    1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
      finiteBridgePartition width height criticalFugacity +
      exitCoefficient * finiteExitPartition width height criticalFugacity := by
  intro height height_pos
  exact critical_finite_strip_identity width height height_pos


theorem finiteArch_le_of_identity {width height : ℕ}
    (identity : 1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
      finiteBridgePartition width height criticalFugacity +
      exitCoefficient * finiteExitPartition width height criticalFugacity) :
    finiteArchPartition width height criticalFugacity ≤ alphaCoefficient⁻¹ := by
  have arch_nonneg : 0 ≤ finiteArchPartition width height criticalFugacity :=
    finiteArchPartition_nonneg (width := width) (height := height) criticalFugacity_pos.le
  have bridge_nonneg : 0 ≤ finiteBridgePartition width height criticalFugacity :=
    finiteBridgePartition_nonneg (width := width) (height := height) criticalFugacity_pos.le
  have exit_nonneg : 0 ≤ finiteExitPartition width height criticalFugacity :=
    finiteExitPartition_nonneg (width := width) (height := height) criticalFugacity_pos.le
  have alpha_pos := alphaCoefficient_pos
  have exit_pos := exitCoefficient_pos
  have weighted_le :
      alphaCoefficient * finiteArchPartition width height criticalFugacity ≤ 1 := by
    nlinarith [mul_nonneg exit_pos.le exit_nonneg]
  rw [inv_eq_one_div]
  rw [le_div_iff₀ alpha_pos]
  simpa [mul_comm] using weighted_le


theorem finiteBridge_le_of_identity {width height : ℕ}
    (identity : 1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
      finiteBridgePartition width height criticalFugacity +
      exitCoefficient * finiteExitPartition width height criticalFugacity) :
    finiteBridgePartition width height criticalFugacity ≤ 1 := by
  have arch_nonneg : 0 ≤ finiteArchPartition width height criticalFugacity :=
    finiteArchPartition_nonneg (width := width) (height := height) criticalFugacity_pos.le
  have exit_nonneg : 0 ≤ finiteExitPartition width height criticalFugacity :=
    finiteExitPartition_nonneg (width := width) (height := height) criticalFugacity_pos.le
  have alpha_pos := alphaCoefficient_pos
  have exit_pos := exitCoefficient_pos
  nlinarith [mul_nonneg alpha_pos.le arch_nonneg, mul_nonneg exit_pos.le exit_nonneg]


theorem critical_arch_bddAbove (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    BddAbove (Set.range fun height : ℕ ↦
      finiteArchPartition width (height + 1) criticalFugacity) := by
  refine ⟨alphaCoefficient⁻¹, ?_⟩
  rintro _ ⟨height, rfl⟩
  exact finiteArch_le_of_identity (identity (height + 1) (by omega))


theorem critical_bridge_bddAbove (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    BddAbove (Set.range fun height : ℕ ↦
      finiteBridgePartition width (height + 1) criticalFugacity) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨height, rfl⟩
  exact finiteBridge_le_of_identity (identity (height + 1) (by omega))


theorem tendsto_finiteArch_critical (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    Tendsto (fun height : ℕ ↦ finiteArchPartition width (height + 1) criticalFugacity)
      atTop (nhds (infiniteArchPartition width criticalFugacity)) := by
  exact tendsto_atTop_ciSup
    ((finiteArchPartition_mono_height width criticalFugacity_pos.le).comp
      (monotone_id.add_const 1))
    (critical_arch_bddAbove width identity)


theorem tendsto_finiteBridge_critical (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    Tendsto (fun height : ℕ ↦ finiteBridgePartition width (height + 1) criticalFugacity)
      atTop (nhds (infiniteBridgePartition width criticalFugacity)) := by
  exact tendsto_atTop_ciSup
    ((finiteBridgePartition_mono_height width criticalFugacity_pos.le).comp
      (monotone_id.add_const 1))
    (critical_bridge_bddAbove width identity)


private theorem infinite_strip_identity_def (width : ℕ) :
    1 = alphaCoefficient * infiniteArchPartition width criticalFugacity +
      infiniteBridgePartition width criticalFugacity +
      exitCoefficient * infiniteExitPartition width := by
  unfold infiniteExitPartition
  field_simp [exitCoefficient_pos.ne']
  ring

theorem tendsto_finiteExit_critical (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    Tendsto (fun height : ℕ ↦ finiteExitPartition width (height + 1) criticalFugacity)
      atTop (nhds (infiniteExitPartition width)) := by
  have archLimit := tendsto_finiteArch_critical width identity
  have bridgeLimit := tendsto_finiteBridge_critical width identity
  have expressionLimit :
      Tendsto (fun height : ℕ ↦
        (1 - alphaCoefficient * finiteArchPartition width (height + 1) criticalFugacity -
          finiteBridgePartition width (height + 1) criticalFugacity) / exitCoefficient)
        atTop (nhds (infiniteExitPartition width)) := by
    simpa [infiniteExitPartition] using
      ((tendsto_const_nhds.sub (archLimit.const_mul alphaCoefficient)).sub bridgeLimit).div_const
        exitCoefficient
  apply expressionLimit.congr'
  filter_upwards [] with height
  have finiteIdentity := identity (height + 1) (by omega)
  field_simp [exitCoefficient_pos.ne']
  nlinarith


theorem infinite_strip_identity (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    1 = alphaCoefficient * infiniteArchPartition width criticalFugacity +
      infiniteBridgePartition width criticalFugacity +
      exitCoefficient * infiniteExitPartition width := by
  have archLimit := tendsto_finiteArch_critical width identity
  have bridgeLimit := tendsto_finiteBridge_critical width identity
  have exitLimit := tendsto_finiteExit_critical width identity
  have rightLimit :=
    ((archLimit.const_mul alphaCoefficient).add bridgeLimit).add
      (exitLimit.const_mul exitCoefficient)
  have rightLimitFromOne :
      Tendsto (fun _height : ℕ ↦ (1 : ℝ)) atTop
        (nhds (alphaCoefficient * infiniteArchPartition width criticalFugacity +
          infiniteBridgePartition width criticalFugacity +
          exitCoefficient * infiniteExitPartition width)) := by
    apply rightLimit.congr'
    filter_upwards [] with height
    exact (identity (height + 1) (by omega)).symm
  exact tendsto_nhds_unique tendsto_const_nhds rightLimitFromOne


theorem infiniteExitPartition_nonneg (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    0 ≤ infiniteExitPartition width := by
  refine isClosed_Ici.mem_of_tendsto
    (tendsto_finiteExit_critical width identity) ?_
  filter_upwards [] with height
  exact finiteExitPartition_nonneg (width := width) (height := height + 1)
    criticalFugacity_pos.le


theorem infiniteBridgePartition_le_one (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    infiniteBridgePartition width criticalFugacity ≤ 1 := by
  apply le_of_tendsto (tendsto_finiteBridge_critical width identity)
  filter_upwards [] with height
  exact finiteBridge_le_of_identity (identity (height + 1) (by omega))


theorem infiniteBridgePartition_nonneg (width : ℕ)
    (identity : ∀ height : ℕ, 1 ≤ height →
      1 = alphaCoefficient * finiteArchPartition width height criticalFugacity +
        finiteBridgePartition width height criticalFugacity +
        exitCoefficient * finiteExitPartition width height criticalFugacity) :
    0 ≤ infiniteBridgePartition width criticalFugacity := by
  apply isClosed_Ici.mem_of_tendsto (tendsto_finiteBridge_critical width identity)
  filter_upwards [] with height
  exact finiteBridgePartition_nonneg (width := width) (height := height + 1)
    criticalFugacity_pos.le


theorem critical_arch_bddAbove_unconditional (width : ℕ) :
    BddAbove (Set.range fun height : ℕ ↦
      finiteArchPartition width (height + 1) criticalFugacity) :=
  critical_arch_bddAbove width (finiteIdentity width)


theorem critical_bridge_bddAbove_unconditional (width : ℕ) :
    BddAbove (Set.range fun height : ℕ ↦
      finiteBridgePartition width (height + 1) criticalFugacity) :=
  critical_bridge_bddAbove width (finiteIdentity width)


theorem tendsto_finiteArch_critical_unconditional (width : ℕ) :
    Tendsto (fun height : ℕ ↦ finiteArchPartition width (height + 1) criticalFugacity)
      atTop (nhds (infiniteArchPartition width criticalFugacity)) :=
  tendsto_finiteArch_critical width (finiteIdentity width)


theorem tendsto_finiteBridge_critical_unconditional (width : ℕ) :
    Tendsto (fun height : ℕ ↦ finiteBridgePartition width (height + 1) criticalFugacity)
      atTop (nhds (infiniteBridgePartition width criticalFugacity)) :=
  tendsto_finiteBridge_critical width (finiteIdentity width)


theorem tendsto_finiteExit_critical_unconditional (width : ℕ) :
    Tendsto (fun height : ℕ ↦ finiteExitPartition width (height + 1) criticalFugacity)
      atTop (nhds (infiniteExitPartition width)) :=
  tendsto_finiteExit_critical width (finiteIdentity width)


theorem infinite_strip_identity_unconditional (width : ℕ) :
    1 = alphaCoefficient * infiniteArchPartition width criticalFugacity +
      infiniteBridgePartition width criticalFugacity +
      exitCoefficient * infiniteExitPartition width :=
  infinite_strip_identity width (finiteIdentity width)


theorem infiniteExitPartition_nonneg_unconditional (width : ℕ) :
    0 ≤ infiniteExitPartition width :=
  infiniteExitPartition_nonneg width (finiteIdentity width)


theorem infiniteBridgePartition_le_one_unconditional (width : ℕ) :
    infiniteBridgePartition width criticalFugacity ≤ 1 :=
  infiniteBridgePartition_le_one width (finiteIdentity width)


theorem infiniteBridgePartition_nonneg_unconditional (width : ℕ) :
    0 ≤ infiniteBridgePartition width criticalFugacity :=
  infiniteBridgePartition_nonneg width (finiteIdentity width)


theorem physical_infinite_strip_identity (physicalWidth : ℕ)
    (_physicalWidth_pos : 1 ≤ physicalWidth) :
    1 = alphaCoefficient * physicalInfiniteArchPartition physicalWidth criticalFugacity +
      physicalInfiniteBridgePartition physicalWidth criticalFugacity +
      exitCoefficient * physicalInfiniteExitPartition physicalWidth := by
  exact infinite_strip_identity_unconditional (physicalWidthIndex physicalWidth)


theorem critical_bridge_recurrence
    (exit_zero : ∀ width : ℕ, infiniteExitPartition width = 0)
    (archCut : ∀ width : ℕ, 1 ≤ width →
      infiniteArchPartition (width + 1) criticalFugacity -
          infiniteArchPartition width criticalFugacity ≤
        criticalFugacity⁻¹ *
          (infiniteBridgePartition (width + 1) criticalFugacity) ^ 2) :
    ∀ width : ℕ, 1 ≤ width →
      infiniteBridgePartition width criticalFugacity ≤
        (alphaCoefficient * criticalFugacity⁻¹) *
            (infiniteBridgePartition (width + 1) criticalFugacity) ^ 2 +
          infiniteBridgePartition (width + 1) criticalFugacity := by
  intro width width_pos
  have currentIdentity := infinite_strip_identity_unconditional width
  have nextIdentity := infinite_strip_identity_unconditional (width + 1)
  rw [exit_zero width, mul_zero, add_zero] at currentIdentity
  rw [exit_zero (width + 1), mul_zero, add_zero] at nextIdentity
  have alpha_pos := alphaCoefficient_pos
  have cut := archCut width width_pos
  nlinarith


theorem critical_bridges_not_summable
    (exit_zero : ∀ width : ℕ, infiniteExitPartition width = 0)
    (archCut : ∀ width : ℕ, 1 ≤ width →
      infiniteArchPartition (width + 1) criticalFugacity -
          infiniteArchPartition width criticalFugacity ≤
        criticalFugacity⁻¹ *
          (infiniteBridgePartition (width + 1) criticalFugacity) ^ 2)
    (bridge_one_pos : 0 < infiniteBridgePartition 1 criticalFugacity) :
    ¬Summable (fun width : ℕ ↦ infiniteBridgePartition width criticalFugacity) := by
  let bridge := fun width : ℕ ↦ infiniteBridgePartition width criticalFugacity
  let k := alphaCoefficient * criticalFugacity⁻¹
  have k_pos : 0 < k := mul_pos alphaCoefficient_pos (inv_pos.mpr criticalFugacity_pos)
  have bridge_nonneg : ∀ width : ℕ, 0 ≤ bridge width := by
    intro width
    exact infiniteBridgePartition_nonneg_unconditional width
  have recurrence : ∀ width : ℕ, 1 ≤ width →
      bridge width ≤ k * (bridge (width + 1)) ^ 2 + bridge (width + 1) :=
    critical_bridge_recurrence exit_zero archCut
  have lowerBound := harmonic_lower_bound k_pos bridge_nonneg bridge_one_pos recurrence
  exact not_summable_of_harmonic_lower_bound
    (harmonicConstant_pos k_pos bridge_one_pos) bridge_nonneg lowerBound

end Submission.StripLimits
