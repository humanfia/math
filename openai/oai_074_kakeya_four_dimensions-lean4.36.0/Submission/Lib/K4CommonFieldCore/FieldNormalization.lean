/- Adapted from: here:o250
Session x0877. -/
import Mathlib

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

/-- A single global normalization preserves the original reference measures.
Its cost is controlled by the given lower bound for the total source mass. -/
theorem field_normalization {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ))
    {K : ℝ} (hK : 0 < K)
    (hdom : μ ≤ ENNReal.ofReal K • (ν.prod volume))
    (htime : μ (univ ×ˢ Icc (0:ℝ) 1)ᶜ=0)
    (hlower : ENNReal.ofReal K⁻¹ ≤ μ univ) :
    μ univ ≤ ENNReal.ofReal K ∧
      IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      (∀ E : Set (α × ℝ), ((μ univ)⁻¹ • μ) E ≤ ENNReal.ofReal K*μ E) ∧
      (μ univ)⁻¹ • μ ≤ ENNReal.ofReal (K^2) • (ν.prod volume) := by
  have hupper : μ univ ≤ ENNReal.ofReal K := by
    calc μ univ = μ (univ ×ˢ Icc (0:ℝ) 1) := by
          rw [← measure_add_measure_compl (MeasurableSet.univ.prod measurableSet_Icc),htime,add_zero]
      _ ≤ (ENNReal.ofReal K • (ν.prod volume)) (univ ×ˢ Icc (0:ℝ) 1) := hdom _
      _ = ENNReal.ofReal K := by simp [Measure.smul_apply,Measure.prod_prod]
  have hpos : μ univ ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (inv_pos.mpr hK)).trans_le hlower)
  have hfinite : μ univ ≠ ∞ := ne_of_lt (hupper.trans_lt ENNReal.ofReal_lt_top)
  have hcancel : ENNReal.ofReal K * ENNReal.ofReal K⁻¹=1 := by
    rw [← ENNReal.ofReal_mul hK.le,mul_inv_cancel₀ hK.ne',ENNReal.ofReal_one]
  have hinv : (μ univ)⁻¹ ≤ ENNReal.ofReal K := by
    rw [← one_div,ENNReal.div_le_iff hpos hfinite]
    calc 1 = ENNReal.ofReal K*ENNReal.ofReal K⁻¹ := hcancel.symm
      _ ≤ ENNReal.ofReal K*μ univ := mul_le_mul' le_rfl hlower
  have hevent (E : Set (α × ℝ)) : ((μ univ)⁻¹ • μ) E ≤ ENNReal.ofReal K*μ E := by
    simpa only [Measure.smul_apply,smul_eq_mul] using mul_le_mul' hinv (le_refl (μ E))
  refine ⟨hupper,⟨?_⟩,hevent,?_⟩
  · simpa only [Measure.smul_apply,smul_eq_mul] using ENNReal.inv_mul_cancel hpos hfinite
  · intro E
    calc _ ≤ ENNReal.ofReal K*μ E := hevent E
      _ ≤ ENNReal.ofReal K*(ENNReal.ofReal K*(ν.prod volume) E) :=
        mul_le_mul' le_rfl (hdom E)
      _ = (ENNReal.ofReal (K^2) • (ν.prod volume)) E := by
        rw [Measure.smul_apply,smul_eq_mul,pow_two,ENNReal.ofReal_mul hK.le,mul_assoc]

/-- The statewise conditional palette constant survives a global rescaling
of the source law without any change to the palette law. -/
theorem palette_bound_smul {Ω Q V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (state : Ω → Q) (vel : Ω → V)
    (π : V → ℝ≥0∞) (K c : ℝ≥0∞)
    (h : ∀ q j, μ {p | state p=q ∧ vel p=j} ≤ K*μ {p | state p=q}*π j) :
    ∀ q j, (c • μ) {p | state p=q ∧ vel p=j} ≤ K*(c • μ) {p | state p=q}*π j := by
  intro q j
  simpa only [Measure.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm] using
    mul_le_mul' (le_refl c) (h q j)

end Submission.Lib.K4CommonFieldCore
