-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/FourierWeights.lean. Namespace and imports adapted.
import Submission.Obl.br3_restricted_root_packet_bounds.Packing
import Submission.Obl.br3_restricted_root_packet_bounds.Decay
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.BoxCoefficient
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.WeightedSeries

open Set Finset MeasureTheory
open scoped BigOperators ContDiff ComplexConjugate

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

noncomputable def frequencyRadius (n : Fin 2 → ℤ) : ℝ := max |(n 0 : ℝ)| |(n 1 : ℝ)|

theorem frequencyRadius_nonneg (n : Fin 2 → ℤ) : 0 ≤ frequencyRadius n :=
  (abs_nonneg (n 0 : ℝ)).trans (le_max_left _ _)

theorem quadratic_count_frequencies (s : Finset (Fin 2 → ℤ)) (r : ℝ) (hr : 1 ≤ r) :
    ((s.filter (fun n => frequencyRadius n ≤ r)).card : ℝ) ≤ 9 * r ^ 2 := by
  classical
  let I : Finset ℤ := Icc ⌈-r⌉ ⌊r⌋
  have hmap : ∀ n ∈ s.filter (fun n => frequencyRadius n ≤ r), (n 0, n 1) ∈ I ×ˢ I := by
    intro n hn
    have hR := (mem_filter.mp hn).2
    have h0 : |(n 0 : ℝ)| ≤ r := (le_max_left _ _).trans hR
    have h1 : |(n 1 : ℝ)| ≤ r := (le_max_right _ _).trans hR
    apply mem_product.mpr
    constructor
    · exact mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp h0).1, Int.le_floor.mpr (abs_le.mp h0).2⟩
    · exact mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp h1).1, Int.le_floor.mpr (abs_le.mp h1).2⟩
  have hc : (s.filter (fun n => frequencyRadius n ≤ r)).card ≤ (I ×ˢ I).card := by
    apply card_le_card_of_injOn (fun n : Fin 2 → ℤ => (n 0, n 1)) hmap
    intro n hn m hm hnm
    funext i
    fin_cases i
    · exact congrArg Prod.fst hnm
    · exact congrArg Prod.snd hnm
  have hI : (I.card : ℝ) ≤ 2 * r + 1 := by
    apply (Submission.Obl.br3_restricted_root_packet_bounds.card_int_interval_le (by linarith : -r ≤ r)).trans_eq
    ring
  calc
    _ ≤ (I.card : ℝ) * I.card := by exact_mod_cast (by simpa only [card_product] using hc)
    _ ≤ (2 * r + 1) * (2 * r + 1) := mul_le_mul hI hI (by positivity) (by linarith)
    _ ≤ 9 * r ^ 2 := by nlinarith

theorem sum_frequency_decay_le (s : Finset (Fin 2 → ℤ)) (m : ℕ) :
    ∑ n ∈ s, 1 / (1 + frequencyRadius n) ^ (m + 3) ≤ 72 := by
  have h := Submission.Obl.br3_restricted_root_packet_bounds.sum_one_add_inv_pow_le
    s frequencyRadius (K := 9) (by norm_num) (fun n hn => frequencyRadius_nonneg n)
    (quadratic_count_frequencies s) m
  norm_num at h ⊢
  exact h

noncomputable def fourierWeight (n : Fin 2 → ℤ) : ℝ := 1 / (1 + frequencyRadius n) ^ 4

theorem fourierWeight_nonneg (n : Fin 2 → ℤ) : 0 ≤ fourierWeight n := by
  dsimp only [fourierWeight]
  positivity

theorem summable_fourierWeight : Summable fourierWeight :=
  summable_of_sum_le fourierWeight_nonneg (fun s => sum_frequency_decay_le s 1)

theorem tsum_fourierWeight_le : (∑' n, fourierWeight n) ≤ 72 :=
  Real.tsum_le_of_sum_le fourierWeight_nonneg (fun s => sum_frequency_decay_le s 1)

/-- One majorant works for every independent smooth window in the class. -/
theorem exists_common_box_coefficient_majorant (A : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : (Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ a →
      tsupport a ⊆ Metric.closedBall 0 (1 / 4 : ℝ) →
      (∀ j x, ‖iteratedFDeriv ℝ j a x‖ ≤ A j) →
      Summable (UnitAddTorus.mFourierCoeff (BoxFourier.lift (fun _ => -(1 / 2 : ℝ)) a)) ∧
      ∀ n, ‖UnitAddTorus.mFourierCoeff (BoxFourier.lift (fun _ => -(1 / 2 : ℝ)) a) n‖ ≤ C * fourierWeight n := by
  obtain ⟨C, hC, hcoeff⟩ := exists_uniform_box_coefficients A 4
  refine ⟨C, hC, ?_⟩
  intro a ha haS haD
  have hb (n : Fin 2 → ℤ) :
      ‖UnitAddTorus.mFourierCoeff (BoxFourier.lift (fun _ => -(1 / 2 : ℝ)) a) n‖ ≤ C * fourierWeight n := by
    simpa only [fourierWeight, frequencyRadius, div_eq_mul_inv, one_mul] using hcoeff a ha haS haD n
  refine ⟨?_, hb⟩
  apply Summable.of_norm
  exact (summable_fourierWeight.mul_left C).of_nonneg_of_le (fun n => norm_nonneg _) hb

/-- Independent windows in the smooth class are all controlled by the
same summable family of common Fourier-mode tests. -/
theorem exists_uniform_common_mode_comparison (A : ℕ → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : (Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ a →
      tsupport a ⊆ Metric.closedBall 0 (1 / 4 : ℝ) →
      (∀ j x, ‖iteratedFDeriv ℝ j a x‖ ≤ A j) →
      ∀ h : (Fin 2 → ℝ) → ℂ,
      MemLp h 2 (volume.restrict (BoxFourier.box (fun _ => -(1 / 2 : ℝ)))) →
      ‖∫ x in BoxFourier.box (fun _ => -(1 / 2 : ℝ)), conj (a x) * h x‖ ^ 2 ≤
        D * (∑' n : Fin 2 → ℤ, fourierWeight n *
          ‖∫ x in BoxFourier.box (fun _ => -(1 / 2 : ℝ)), conj (BoxFourier.boxExp n x) * h x‖ ^ 2) := by
  obtain ⟨C, hC, hmajorant⟩ := exists_common_box_coefficient_majorant A
  refine ⟨72 * C ^ 2, by positivity, ?_⟩
  intro a ha haS haD h hh
  let corner : Fin 2 → ℝ := fun _ => -(1 / 2 : ℝ)
  let Z : (Fin 2 → ℤ) → ℂ := fun n => ∫ x in BoxFourier.box corner, conj (BoxFourier.boxExp n x) * h x
  have hacompact : HasCompactSupport a :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 4 : ℝ)).of_isClosed_subset (isClosed_tsupport a) haS
  have haG : MemLp a 2 volume := ha.continuous.memLp_of_hasCompactSupport hacompact
  have haB : MemLp a 2 (volume.restrict (BoxFourier.box corner)) :=
    MemLp.mono_measure Measure.restrict_le_self haG
  have hzsum := BoxFourier.hasSum_box_parseval_sq corner hh
  have hzbound (n : Fin 2 → ℤ) : ‖Z n‖ ^ 2 ≤ ∫ x in BoxFourier.box corner, ‖h x‖ ^ 2 := by
    have hb := hzsum.summable.sum_le_tsum ({n} : Finset (Fin 2 → ℤ)) (fun i hi => sq_nonneg _)
    simpa only [Finset.sum_singleton, hzsum.tsum_eq] using hb
  have hEs : Summable (fun n => fourierWeight n * ‖Z n‖ ^ 2) :=
    (summable_fourierWeight.mul_right (∫ x in BoxFourier.box corner, ‖h x‖ ^ 2)).of_nonneg_of_le
      (fun n => mul_nonneg (fourierWeight_nonneg n) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left (hzbound n) (fourierWeight_nonneg n))
  have hbn (n : Fin 2 → ℤ) :
      ‖conj (∫ x in BoxFourier.box corner, conj (BoxFourier.boxExp n x) * a x)‖ ≤ C * fourierWeight n := by
    rw [Complex.norm_conj, ← BoxFourier.mFourierCoeff_lift]
    exact (hmajorant a ha haS haD).2 n
  have hs := BoxFourier.hasSum_box_parseval corner hh haB
  have hb := norm_sq_hasSum_le_weighted fourierWeight
    (fun n => conj (∫ x in BoxFourier.box corner, conj (BoxFourier.boxExp n x) * a x)) Z
    (∫ x in BoxFourier.box corner, conj (a x) * h x)
    fourierWeight_nonneg hbn summable_fourierWeight hEs hs
  have hE0 : 0 ≤ ∑' n, fourierWeight n * ‖Z n‖ ^ 2 :=
    tsum_nonneg (fun n => mul_nonneg (fourierWeight_nonneg n) (sq_nonneg _))
  apply hb.trans
  calc
    _ ≤ C ^ 2 * 72 * (∑' n, fourierWeight n * ‖Z n‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hE0
      exact mul_le_mul_of_nonneg_left tsum_fourierWeight_le (sq_nonneg C)
    _ = _ := by ring

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
