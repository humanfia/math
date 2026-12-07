import Submission.Obl.k4_horizontal_supercritical_rate_candidates.Charts
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.ShortSegments

namespace Submission.Obl.k4_horizontal_supercritical_rate_candidates

open MeasureTheory Set

/-- An incidence law dominated by the original prior times time preserves
every almost-everywhere property of that prior. -/
theorem ae_prior_of_incidence_domination {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure (α × ℝ)) (C : ENNReal)
    (hdom : μ ≤ C • ν.prod volume) {P : α → Prop} (hP : ∀ᵐ l ∂ν, P l) :
    ∀ᵐ p ∂μ, P p.1 := by
  have hnull : (ν.prod volume) {p : α × ℝ | ¬ P p.1} = 0 := by
    have heq : {p : α × ℝ | ¬ P p.1} = ({l | ¬ P l} ×ˢ (univ : Set ℝ)) := by
      ext p
      simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true]
    rw [heq, Measure.prod_prod, ae_iff.mp hP, zero_mul]
  apply ae_iff.mpr
  have h := hdom {p : α × ℝ | ¬ P p.1}
  have hz : μ {p : α × ℝ | ¬ P p.1} ≤ 0 := by
    simpa only [Measure.smul_apply, smul_eq_mul, hnull, mul_zero] using h
  exact le_antisymm hz bot_le

/-- Full-time horizontal signal bounds control both hidden coefficients;
the four other coefficients retain the original prior bound. -/
theorem horizontal_native_coefficients_ae {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure (α × ℝ)) (C : ENNReal)
    (b : α → Fin 6 → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hdom : μ ≤ C • ν.prod volume)
    (hbase : ∀ᵐ l ∂ν, |b l 0| + |b l 1| + |b l 3| + |b l 4| ≤ K)
    (hhidden : ∀ᵐ p ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, |b p.1 2 + t * b p.1 5| ≤ K) :
    ∀ᵐ p ∂μ, ∀ i, |b p.1 i| ≤ 2 * K := by
  have hbase' := ae_prior_of_incidence_domination ν μ C hdom hbase
  filter_upwards [hbase', hhidden] with p hp hh
  have h₂ : |b p.1 2| ≤ K := by simpa using hh 0 (by norm_num)
  have h₅ : |b p.1 5| ≤ 2 * K := by
    have h := Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.affine_slope_bound
      (m := b p.1 5) (d := b p.1 2) (s := 0) (e := 1) (V := K)
      (by norm_num) (by simpa using hh 0 (by norm_num))
      (by simpa only [mul_one, one_mul, add_comm] using hh 1 (by norm_num))
    simpa only [sub_zero, div_one] using h
  intro i
  fin_cases i
  · change |b p.1 0| ≤ 2 * K
    linarith only [hp, hK, abs_nonneg (b p.1 1), abs_nonneg (b p.1 3), abs_nonneg (b p.1 4)]
  · change |b p.1 1| ≤ 2 * K
    linarith only [hp, hK, abs_nonneg (b p.1 0), abs_nonneg (b p.1 3), abs_nonneg (b p.1 4)]
  · change |b p.1 2| ≤ 2 * K
    linarith only [h₂, hK]
  · change |b p.1 3| ≤ 2 * K
    linarith only [hp, hK, abs_nonneg (b p.1 0), abs_nonneg (b p.1 1), abs_nonneg (b p.1 4)]
  · change |b p.1 4| ≤ 2 * K
    linarith only [hp, hK, abs_nonneg (b p.1 0), abs_nonneg (b p.1 1), abs_nonneg (b p.1 3)]
  · exact h₅

def nativeGoodSet {α : Type*} (b : α → Fin 6 → ℝ) (K ζ : ℝ) : Set α :=
  {l | (∀ i, |b l i| ≤ 2 * K) ∧ |b l 4 + b l 0| ≤ ζ}

theorem measurableSet_nativeGoodSet {α : Type*} [MeasurableSpace α]
    {b : α → Fin 6 → ℝ} (hb : Measurable b) (K ζ : ℝ) :
    MeasurableSet (nativeGoodSet b K ζ) := by
  have hcoeff : MeasurableSet (⋂ i : Fin 6, {l | |b l i| ≤ 2 * K}) :=
    MeasurableSet.iInter (fun i => measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hb)) measurable_const)
  have hhor : MeasurableSet {l | |b l 4 + b l 0| ≤ ζ} :=
    measurableSet_le (by fun_prop) measurable_const
  simpa only [nativeGoodSet, ofPred_and, ofPred_forall] using hcoeff.inter hhor

end Submission.Obl.k4_horizontal_supercritical_rate_candidates
