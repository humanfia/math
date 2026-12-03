-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/OriginalInformationClass.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.ReferenceInformation
import Submission.Lib.BR3ChartChain

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChain
open scoped Classical

/-- On a positive original atom, the two original-reference information
conventions agree. All four original marginals remain fixed. -/
theorem original_density_eq_log_ratio
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (x : Ω → X) (y : Ω → Y) (c : Ω → C)
    (ω : Ω) (hω : 0 < p ω) :
    ReferenceInformation.density p x y c ω = originalObservationLogRatio p x y c ω := by
  have hxyz := fiber_mass_pos p hp (fun v => (x v, y v, c v)) ω hω
  have hx := fiber_mass_pos p hp (fun v => (x v, c v)) ω hω
  have hy := fiber_mass_pos p hp (fun v => (y v, c v)) ω hω
  have hc := fiber_mass_pos p hp c ω hω
  unfold ReferenceInformation.density originalObservationLogRatio
  rw [Real.log_div (mul_pos hxyz hc).ne' (mul_pos hx hy).ne',
    Real.log_mul hxyz.ne' hc.ne', Real.log_mul hx.ne' hy.ne']
  ring

/-- A bounded-width class of ORIGINAL coarse-information values provides
BOTH sides of the actual coarse-information bound under the final chart
mixture law. Zero later masses and arbitrarily small tube probabilities
are allowed. The sole density error is log K. -/
theorem original_class_information_bounds
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {K L U : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C)
    (hclass : ∀ ω, 0 < q ω → L ≤ originalObservationLogRatio p x y c ω ∧
      originalObservationLogRatio p x y c ω ≤ U) :
    L - Real.log K ≤ information (tableMeasure q) x y c ∧
      information (tableMeasure q) x y c ≤ U + Real.log K := by
  have hchange := abs_le.mp
    (ReferenceInformation.information_reference_abs_le_log p q hp hq hp1 hq1 hK hdom x y c)
  have hpoint (ω : Ω) :
      q ω * L ≤ q ω * ReferenceInformation.density p x y c ω ∧
      q ω * ReferenceInformation.density p x y c ω ≤ q ω * U := by
    by_cases hzero : q ω = 0
    · simp only [hzero, zero_mul, le_refl, and_self]
    · have hpos := lt_of_le_of_ne (hq ω) (Ne.symm hzero)
      have hpω : 0 < p ω := by nlinarith only [hdom ω, hpos, hK]
      rw [original_density_eq_log_ratio p hp x y c ω hpω]
      exact ⟨mul_le_mul_of_nonneg_left (hclass ω hpos).1 hpos.le,
        mul_le_mul_of_nonneg_left (hclass ω hpos).2 hpos.le⟩
  have hlower := sum_le_sum (s := (univ : Finset Ω)) (fun ω _ => (hpoint ω).1)
  have hupper := sum_le_sum (s := (univ : Finset Ω)) (fun ω _ => (hpoint ω).2)
  rw [← sum_mul, hq1, one_mul] at hlower
  rw [← sum_mul, hq1, one_mul] at hupper
  change L ≤ ReferenceInformation.reference p q x y c at hlower
  change ReferenceInformation.reference p q x y c ≤ U at hupper
  constructor <;> linarith only [hchange.1, hchange.2, hlower, hupper]

end Submission.Obl.br3_ren_wang.WeightedChart
