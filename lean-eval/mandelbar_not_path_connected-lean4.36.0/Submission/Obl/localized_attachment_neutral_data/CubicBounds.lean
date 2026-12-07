import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.CubicJet
import Submission.Seed.Mandelbar.CW

/-! Explicit quadratic and cubic coefficient bounds near the marked component. -/

open Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.localized_attachment_neutral_data

private lemma norm_ge_of_sq {w : ℂ} {L : ℝ}
    (h : L ^ 2 ≤ w.re ^ 2 + w.im ^ 2) : L ≤ ‖w‖ := by
  have := Complex.sq_norm w
  simp only [Complex.normSq_apply] at this
  nlinarith [norm_nonneg w]

private lemma disk_norm_bounds {w m : ℂ} {r l u L U : ℝ}
    (hw : ‖w - m‖ ≤ r) (hl : l ≤ ‖m‖) (hu : ‖m‖ ≤ u)
    (hL : L ≤ l - r) (hU : u + r ≤ U) : L ≤ ‖w‖ ∧ ‖w‖ ≤ U := by
  have h1 := norm_sub_norm_le m w
  rw [norm_sub_rev] at h1
  have h2 := norm_le_norm_sub_add w m
  constructor <;> linarith

lemma localized_five_orbit_norm_bounds {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27) :
    (117 / 100 ≤ ‖(Tantibar c)^[1] z‖ ∧ ‖(Tantibar c)^[1] z‖ ≤ 121 / 100) ∧
    (58 / 100 ≤ ‖(Tantibar c)^[2] z‖ ∧ ‖(Tantibar c)^[2] z‖ ≤ 67 / 100) ∧
    (144 / 100 ≤ ‖(Tantibar c)^[3] z‖ ∧ ‖(Tantibar c)^[3] z‖ ≤ 157 / 100) ∧
    (88 / 100 ≤ ‖(Tantibar c)^[4] z‖ ∧ ‖(Tantibar c)^[4] z‖ ≤ 13 / 10) := by
  have h0 : ‖z - 0‖ ≤ 1 / 27 := by simpa using hz
  have h1 : ‖(Tantibar c)^[1] z - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 57 / 5000 :=
    disk_step (B := 0) (e := 0) hc h0 (by simp)
      (norm_tantibar_cW_sub_le le_rfl (by norm_num)) (by norm_num)
  have h2 : ‖(Tantibar c)^[2] z - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ 187 / 5000 :=
    disk_step (B := 5951 / 5000) (e := 1 / 1000000) hc h1
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have h3 : ‖(Tantibar c)^[3] z - ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ 59 / 1000 :=
    disk_step (B := 781 / 1250) (e := 1 / 1000000) hc h2
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have h4 : ‖(Tantibar c)^[4] z - ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ 1 / 5 :=
    disk_step (B := 3011 / 2000) (e := 1 / 1000000) hc h3
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact disk_norm_bounds (l := 119 / 100) (u := 5951 / 5000) h1
      (norm_ge_of_sq (by norm_num)) (norm_le_of_sq_le (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  · exact disk_norm_bounds (l := 62 / 100) (u := 781 / 1250) h2
      (norm_ge_of_sq (by norm_num)) (norm_le_of_sq_le (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  · exact disk_norm_bounds (l := 3 / 2) (u := 3011 / 2000) h3
      (norm_ge_of_sq (by norm_num)) (norm_le_of_sq_le (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  · exact disk_norm_bounds (l := 109 / 100) (u := 1091 / 1000) h4
      (norm_ge_of_sq (by norm_num)) (norm_le_of_sq_le (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

private lemma jet_coefficient_bounds_step {c z : ℂ} {n : ℕ}
    {L V A b B D A' b' B' D' : ℝ}
    (hL : L ≤ ‖(Tantibar c)^[n] z‖) (hV : ‖(Tantibar c)^[n] z‖ ≤ V)
    (ha : ‖(jet c z n).a‖ ≤ A) (hb : b ≤ ‖(jet c z n).b‖)
    (hB : ‖(jet c z n).b‖ ≤ B) (hd : ‖cubicJet c z n‖ ≤ D)
    (hL0 : 0 ≤ L) (hb0 : 0 ≤ b)
    (hA' : 2 * V * A ≤ A') (hb' : b' ≤ 2 * L * b - A ^ 2)
    (hB' : A ^ 2 + 2 * V * B ≤ B') (hD' : 2 * A * B + 2 * V * D ≤ D') :
    ‖(jet c z (n + 1)).a‖ ≤ A' ∧ b' ≤ ‖(jet c z (n + 1)).b‖ ∧
      ‖(jet c z (n + 1)).b‖ ≤ B' ∧ ‖cubicJet c z (n + 1)‖ ≤ D' := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans ha
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hd
  have hV0 : 0 ≤ V := (norm_nonneg _).trans hV
  have hs : ‖(jet c z n).a‖ ^ 2 ≤ A ^ 2 := by gcongr
  have hmul : 2 * L * b ≤ 2 * ‖(Tantibar c)^[n] z‖ * ‖(jet c z n).b‖ := by gcongr
  have hmul' : 2 * ‖(Tantibar c)^[n] z‖ * ‖(jet c z n).b‖ ≤ 2 * V * B := by gcongr
  have hlow := norm_sub_norm_le
    (2 * conj (jet c z n).v * conj (jet c z n).b)
    (-(conj (jet c z n).a ^ 2))
  have he : 2 * conj (jet c z n).v * conj (jet c z n).b -
      -(conj (jet c z n).a ^ 2) = (jet c z (n + 1)).b := by
    simp only [jet]
    ring
  rw [he] at hlow
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_ofNat, jet_value] at hlow
  refine ⟨?_, by linarith, ?_, ?_⟩
  · simp only [jet, norm_mul, Complex.norm_conj, Complex.norm_ofNat, jet_value]
    exact (by gcongr : 2 * ‖(Tantibar c)^[n] z‖ * ‖(jet c z n).a‖ ≤ 2 * V * A).trans hA'
  · calc ‖(jet c z (n + 1)).b‖ ≤
        ‖(jet c z n).a‖ ^ 2 + 2 * ‖(Tantibar c)^[n] z‖ * ‖(jet c z n).b‖ := by
          have hsum := norm_add_le ((conj (jet c z n).a) ^ (2 : ℕ))
            (2 * conj (jet c z n).v * conj (jet c z n).b)
          rw [norm_pow, Complex.norm_conj] at hsum
          simpa only [jet, norm_mul, Complex.norm_conj, Complex.norm_ofNat, jet_value] using hsum
      _ ≤ A ^ 2 + 2 * V * B := add_le_add hs hmul'
      _ ≤ B' := hB'
  · calc ‖cubicJet c z (n + 1)‖ ≤
        2 * ‖(jet c z n).a‖ * ‖(jet c z n).b‖ +
          2 * ‖(Tantibar c)^[n] z‖ * ‖cubicJet c z n‖ := by
          simpa only [cubicJet, norm_mul, Complex.norm_conj, Complex.norm_ofNat, jet_value] using
            norm_add_le (2 * conj (jet c z n).a * conj (jet c z n).b)
              (2 * conj (jet c z n).v * conj (cubicJet c z n))
      _ ≤ 2 * A * B + 2 * V * D := by gcongr
      _ ≤ D' := hD'

/-- Rational bounds with substantial margin: `|b| ≥ 12` and `|d| ≤ 33`. -/
theorem localized_cubic_coefficient_bounds {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27) :
    12 ≤ ‖(jet c z 5).b‖ ∧ ‖cubicJet c z 5‖ ≤ 33 := by
  obtain ⟨h1, h2, h3, h4⟩ := localized_five_orbit_norm_bounds hc hz
  have ha1 : ‖(jet c z 1).a‖ ≤ 3 / 40 := by
    simp only [jet, map_one, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_conj]
    linarith
  have hb1 : (jet c z 1).b = 1 := by simp [jet]
  have hd1 : cubicJet c z 1 = 0 := by simp [cubicJet, jet]
  have j2 := jet_coefficient_bounds_step h1.1 h1.2 ha1
    (show (1 : ℝ) ≤ ‖(jet c z 1).b‖ by rw [hb1, norm_one])
    (show ‖(jet c z 1).b‖ ≤ (1 : ℝ) by rw [hb1, norm_one])
    (show ‖cubicJet c z 1‖ ≤ (0 : ℝ) by rw [hd1, norm_zero])
    (A' := 19 / 100) (b' := 23 / 10) (B' := 5 / 2) (D' := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have j3 := jet_coefficient_bounds_step h2.1 h2.2 j2.1 j2.2.1 j2.2.2.1 j2.2.2.2
    (A' := 13 / 50) (b' := 13 / 5) (B' := 7 / 2) (D' := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have j4 := jet_coefficient_bounds_step h3.1 h3.2 j3.1 j3.2.1 j3.2.2.1 j3.2.2.2
    (A' := 41 / 50) (b' := 37 / 5) (B' := 56 / 5) (D' := 28 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have j5 := jet_coefficient_bounds_step h4.1 h4.2 j4.1 j4.2.1 j4.2.2.1 j4.2.2.2
    (A' := 11 / 5) (b' := 12) (B' := 30) (D' := 33)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨j5.2.1, j5.2.2.2⟩

/-- The localized neutral fifth return has no degeneration beyond a cubic cusp. -/
theorem localized_neutral_third_derivative_ne_zero {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (ha : ‖(jet c z 5).a‖ = 1) :
    deriv (deriv (deriv ((Tantibar c)^[10]))) z ≠ 0 := by
  obtain ⟨hb, hd⟩ := localized_cubic_coefficient_bounds hc hz
  exact deriv_third_ten_ne_zero_of_cubic_bound hfix ha (by nlinarith)


lemma norm_jet_five_eq_one_of_neutral {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1) : ‖(jet c z 5).a‖ = 1 := by
  have hv : (jet c z 5).v = z := by simpa only [jet_value] using hfix
  rw [deriv_ten, show (10 : ℕ) = 5 + 5 by rfl, jet_slope_add, hv] at hd
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Complex.conj_conj] at hd
  have hn := congrArg norm hd
  simp only [norm_mul, Complex.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg (jet c z 5).a]

/-- In the marked parameter and critical-point disks, a neutral fifth return
has strictly positive normalized cubic term. -/
theorem localized_neutral_cubic_phase_positive {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1) :
    0 < ((jet c z 5).a * deriv (deriv (deriv ((Tantibar c)^[10]))) z).re ∧
      ((jet c z 5).a * deriv (deriv (deriv ((Tantibar c)^[10]))) z).im = 0 := by
  obtain ⟨hb, hcub⟩ := localized_cubic_coefficient_bounds hc hz
  exact deriv_third_ten_phase_positive hfix (norm_jet_five_eq_one_of_neutral hfix hd)
    (by nlinarith)

end Submission.Obl.localized_attachment_neutral_data
