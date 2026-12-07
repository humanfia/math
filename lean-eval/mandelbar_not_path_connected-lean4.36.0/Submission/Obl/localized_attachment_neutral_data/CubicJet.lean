import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Cubic coefficients of antiholomorphic iterates

The cubic coefficient of the square of a neutral antiholomorphic germ cannot
vanish when its own cubic term is smaller than the square of its quadratic term.
-/

open Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.localized_attachment_neutral_data

/-- Third Taylor coefficient, conjugating the displacement at odd times. -/
def cubicJet (c z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => 2 * conj (jet c z n).a * conj (jet c z n).b +
      2 * conj (jet c z n).v * conj (cubicJet c z n)

lemma holoJet_quadratic_hasDerivAt (c : ℂ) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun x => (holoJet c n x).b)
      (3 * cubicJet c ((conj : ℂ → ℂ)^[n] w) n) w := by
  induction n generalizing w with
  | zero =>
      simpa [holoJet, jet, cubicJet] using hasDerivAt_const w (0 : ℂ)
  | succ n ih =>
      obtain ⟨hv, ha⟩ := holoJet_hasDerivAt c n (conj w)
      have hb := (ih (conj w)).conj_conj
      have hv' := hv.conj_conj
      have ha' := ha.conj_conj
      simp only [Function.comp_def, map_mul, map_ofNat, Complex.conj_conj] at hv' ha' hb
      have hd := (ha'.pow 2).add ((hv'.const_mul 2).mul hb)
      convert hd using 1
      · funext x
        simp [holoJet_succ]
      · simp only [cubicJet, holoJet, Function.iterate_succ_apply]
        ring

lemma deriv_third_ten (c w : ℂ) :
    deriv (deriv (deriv ((Tantibar c)^[10]))) w = 6 * cubicJet c w 10 := by
  have hb := holoJet_quadratic_hasDerivAt c 10 w
  have he : deriv (deriv ((Tantibar c)^[10])) = fun x => 2 * (holoJet c 10 x).b := by
    funext x
    simp only [holoJet_ten, deriv_deriv_ten]
  rw [he]
  calc deriv (fun x => 2 * (holoJet c 10 x).b) w =
        2 * (3 * cubicJet c ((conj : ℂ → ℂ)^[10] w) 10) := (hb.const_mul 2).deriv
    _ = 6 * cubicJet c w 10 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Complex.conj_conj]
      ring

lemma quadratic_jet_add (c z : ℂ) (n m : ℕ) :
    (jet c z (n + m)).b =
      (jet c ((Tantibar c)^[n] z) m).a * (conj : ℂ → ℂ)^[m] (jet c z n).b +
      (jet c ((Tantibar c)^[n] z) m).b * ((conj : ℂ → ℂ)^[m] (jet c z n).a) ^ 2 := by
  induction m with
  | zero => simp [jet]
  | succ m ih =>
      have hv : (jet c z (n + m)).v = (jet c ((Tantibar c)^[n] z) m).v := by
        simp only [jet_value]
        rw [Nat.add_comm n m, Function.iterate_add_apply]
      have ha := jet_slope_add c z n m
      simp only [jet_value] at ha
      rw [show n + (m + 1) = (n + m) + 1 by omega]
      simp only [jet, ih, hv, ha, Function.iterate_succ_apply', map_mul, map_add, map_pow]
      ring

lemma cubic_jet_add (c z : ℂ) (n m : ℕ) :
    cubicJet c z (n + m) =
      (jet c ((Tantibar c)^[n] z) m).a * (conj : ℂ → ℂ)^[m] (cubicJet c z n) +
      2 * (jet c ((Tantibar c)^[n] z) m).b *
        (conj : ℂ → ℂ)^[m] (jet c z n).a * (conj : ℂ → ℂ)^[m] (jet c z n).b +
      cubicJet c ((Tantibar c)^[n] z) m * ((conj : ℂ → ℂ)^[m] (jet c z n).a) ^ 3 := by
  induction m with
  | zero => simp [jet, cubicJet]
  | succ m ih =>
      have hv : (jet c z (n + m)).v = (jet c ((Tantibar c)^[n] z) m).v := by
        simp only [jet_value]
        rw [Nat.add_comm n m, Function.iterate_add_apply]
      have ha := jet_slope_add c z n m
      simp only [jet_value] at ha
      rw [show n + (m + 1) = (n + m) + 1 by omega]
      simp only [cubicJet, ih, hv, ha, quadratic_jet_add, jet,
        Function.iterate_succ_apply', map_mul, map_add, map_pow, map_ofNat]
      ring

lemma cubic_jet_ten_of_five {c z : ℂ} (hz : (Tantibar c)^[5] z = z) :
    cubicJet c z 10 = (jet c z 5).a * conj (cubicJet c z 5) +
      2 * (jet c z 5).b * conj (jet c z 5).a * conj (jet c z 5).b +
      cubicJet c z 5 * conj (jet c z 5).a ^ 3 := by
  rw [show (10 : ℕ) = 5 + 5 by rfl, cubic_jet_add, hz]
  simp [Function.iterate_succ_apply, Complex.conj_conj]

/-- Quantitative lower bound on the cubic coefficient of a square. -/
lemma norm_cubic_square_ge {a b d : ℂ} (ha : ‖a‖ = 1) :
    2 * ‖b‖ ^ 2 - 2 * ‖d‖ ≤
      ‖a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3‖ := by
  have h : ‖2 * b * conj a * conj b‖ ≤
      ‖a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3‖ +
        ‖a * conj d‖ + ‖d * conj a ^ 3‖ := by
    calc ‖2 * b * conj a * conj b‖ =
        ‖(a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3) -
          a * conj d - d * conj a ^ 3‖ := by congr 1; ring
      _ ≤ ‖(a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3) -
          a * conj d‖ + ‖d * conj a ^ 3‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  norm_num [norm_mul, norm_pow, Complex.norm_conj, ha] at h
  nlinarith

lemma cubic_square_ne_zero {a b d : ℂ} (ha : ‖a‖ = 1) (hbd : ‖d‖ < ‖b‖ ^ 2) :
    a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3 ≠ 0 := by
  intro h0
  have h := norm_cubic_square_ge (b := b) (d := d) ha
  rw [h0, norm_zero] at h
  linarith

/-- A neutral fifth return whose cubic coefficient is small has a nonzero
third derivative in the tenth return, including when the second derivative vanishes. -/
theorem deriv_third_ten_ne_zero_of_cubic_bound {c z : ℂ}
    (hz : (Tantibar c)^[5] z = z) (ha : ‖(jet c z 5).a‖ = 1)
    (hbd : ‖cubicJet c z 5‖ < ‖(jet c z 5).b‖ ^ 2) :
    deriv (deriv (deriv ((Tantibar c)^[10]))) z ≠ 0 := by
  rw [deriv_third_ten, cubic_jet_ten_of_five hz]
  exact mul_ne_zero (by norm_num) (cubic_square_ne_zero ha hbd)


/-- In coordinates making the antiholomorphic linear part conjugation, the cubic
coefficient of the square is real and positive under the quantitative bound. -/
lemma cubic_square_phase_positive {a b d : ℂ} (ha : ‖a‖ = 1)
    (hbd : ‖d‖ < ‖b‖ ^ 2) :
    0 < (a * (a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3)).re ∧
      (a * (a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3)).im = 0 := by
  have haa : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have he : a * (a * conj d + 2 * b * conj a * conj b + d * conj a ^ 3) =
      d * conj a ^ 2 + conj (d * conj a ^ 2) + 2 * (b * conj b) := by
    simp only [map_mul, map_pow, Complex.conj_conj]
    linear_combination (2 * b * conj b + d * conj a ^ 2) * haa
  have hn : ‖d * conj a ^ 2‖ = ‖d‖ := by
    rw [norm_mul, norm_pow, Complex.norm_conj, ha]
    norm_num
  have hbound := (abs_le.mp (Complex.abs_re_le_norm (d * conj a ^ 2))).1
  rw [hn] at hbound
  have hbb : 2 * (b * conj b) = ((2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [he, hbb]
  constructor
  · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    linarith
  · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]
    ring

/-- The normalized cubic coefficient is positive in the small-cubic regime. -/
theorem deriv_third_ten_phase_positive {c z : ℂ}
    (hz : (Tantibar c)^[5] z = z) (ha : ‖(jet c z 5).a‖ = 1)
    (hbd : ‖cubicJet c z 5‖ < ‖(jet c z 5).b‖ ^ 2) :
    0 < ((jet c z 5).a * deriv (deriv (deriv ((Tantibar c)^[10]))) z).re ∧
      ((jet c z 5).a * deriv (deriv (deriv ((Tantibar c)^[10]))) z).im = 0 := by
  obtain ⟨hre, him⟩ := cubic_square_phase_positive ha hbd
  rw [deriv_third_ten, cubic_jet_ten_of_five hz,
    show ∀ a d : ℂ, a * (6 * d) = 6 * (a * d) by intros; ring]
  generalize (jet c z 5).a * ((jet c z 5).a * conj (cubicJet c z 5) +
    2 * (jet c z 5).b * conj (jet c z 5).a * conj (jet c z 5).b +
    cubicJet c z 5 * conj (jet c z 5).a ^ 3) = u at hre him ⊢
  constructor
  · simpa using mul_pos (by norm_num : (0 : ℝ) < 6) hre
  · simp [him]


end Submission.Obl.localized_attachment_neutral_data
