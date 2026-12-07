import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.CubicBounds
import Submission.Obl.localized_attachment_neutral_data.AntiPolynomial
import Submission.Obl.localized_attachment_neutral_data.TwoCycleAttraction
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-! Near a localized cubic cusp, genuine fifth-return two-cycles are attracting. -/

open Complex Polynomial Function Filter Topology Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.localized_attachment_neutral_data

lemma cusp_secant_phase_positive {a b d : ℂ} (ha : ‖a‖ = 1)
    (hb : a * conj b + b * conj a ^ 2 = 0) (hd : ‖d‖ < ‖b‖ ^ 2) :
    0 < ((conj a * conj d - conj b ^ 2) * a ^ 3).re := by
  have haa : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have hb' : a ^ 3 * conj b ^ 2 = -(b * conj b) := by
    linear_combination a ^ 2 * conj b * hb - b * conj b * (a * conj a + 1) * haa
  have he : (conj a * conj d - conj b ^ 2) * a ^ 3 =
      conj (d * conj a ^ 2) + b * conj b := by
    simp only [map_mul, map_pow, Complex.conj_conj]
    linear_combination a ^ 2 * conj d * haa - hb'
  have hn : ‖d * conj a ^ 2‖ = ‖d‖ := by
    simp only [norm_mul, norm_pow, Complex.norm_conj, ha, one_pow, mul_one]
  have hre := (abs_le.mp (Complex.abs_re_le_norm (d * conj a ^ 2))).1
  rw [hn] at hre
  rw [he, Complex.mul_conj', ← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
  linarith

lemma quadratic_jet_ten_zero_of_cusp {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z) (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0) :
    (jet c z 5).a * conj (jet c z 5).b + (jet c z 5).b * conj (jet c z 5).a ^ 2 = 0 := by
  rw [deriv_deriv_ten, show (10 : ℕ) = 5 + 5 by rfl, quadratic_jet_add, hfix] at hd2
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Complex.conj_conj] at hd2
  exact (mul_eq_zero.mp hd2).resolve_left (by norm_num)

lemma norm_deriv_ten_of_five_image {c x y : ℂ} (hxy : (Tantibar c)^[5] x = y) :
    ‖deriv ((Tantibar c)^[10]) x‖ =
      ‖(holomorphicFive c).derivative.eval x * (holomorphicFive c).derivative.eval y‖ := by
  let p := holomorphicFive c
  have hf : (Tantibar c)^[5] = fun w => conj (p.eval w) := by
    funext w
    simp [p, holomorphicFive_eval]
  have he : (Tantibar c)^[10] = fun w => conj (p.eval (conj (p.eval w))) := by
    funext w
    rw [show (10 : ℕ) = 5 + 5 by rfl, Function.iterate_add_apply, hf]
  have hp : p.eval x = conj y := by rw [holomorphicFive_eval, hxy]
  have hd : HasDerivAt (fun w => conj (p.eval (conj w)))
      (conj (p.derivative.eval y)) (p.eval x) := by
    rw [hp]
    exact (p.hasDerivAt y).conj_conj
  have hder := (hd.comp x (p.hasDerivAt x)).deriv
  simp only [Function.comp_def] at hder
  rw [he, hder]
  simp only [norm_mul, Complex.norm_conj]
  ring

/-- A localized neutral cusp has a neighborhood where all genuine two-cycles
of the fifth return are attracting for the tenth return. -/
theorem localized_cusp_eventually_two_cycle_attracting {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0) :
    ∀ᶠ v : ℂ × ℂ × ℂ in 𝓝 (c, z, z),
      v.2.1 ≠ v.2.2 → (Tantibar v.1)^[5] v.2.1 = v.2.2 →
      (Tantibar v.1)^[5] v.2.2 = v.2.1 →
      ‖deriv ((Tantibar v.1)^[10]) v.2.1‖ < 1 := by
  obtain ⟨hb, hd⟩ := localized_cubic_coefficient_bounds hc hz
  have hphase := cusp_secant_phase_positive (norm_jet_five_eq_one_of_neutral hfix hd1)
    (quadratic_jet_ten_zero_of_cusp hfix hd2)
    (show ‖cubicJet c z 5‖ < ‖(jet c z 5).b‖ ^ 2 by nlinarith)
  have hpos : 0 < (((holomorphicFive c).derivative.eval z *
      (taylor z (holomorphicFive c)).coeff 3 - (taylor z (holomorphicFive c)).coeff 2 ^ 2) *
      conj ((holomorphicFive c).derivative.eval z) ^ 3).re := by
    simpa only [holomorphicFive_derivative, holomorphicFive_taylor_two,
      holomorphicFive_taylor_three, Complex.conj_conj] using hphase
  have hev := eventually_attracting_two_cycles holomorphicFive 33 holomorphicFive_degree_lt
    continuous_holomorphicFive_coeff c z hpos
  filter_upwards [hev] with v hv hne hxy hyx
  rw [norm_deriv_ten_of_five_image hxy]
  exact hv hne (by rw [holomorphicFive_eval, hxy]) (by rw [holomorphicFive_eval, hyx])

/-- Metric form of local two-cycle attraction at a cusp. -/
theorem localized_cusp_two_cycle_attracting {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a x y : ℂ, dist a c < r → dist x z < r → dist y z < r →
      x ≠ y → (Tantibar a)^[5] x = y → (Tantibar a)^[5] y = x →
      ‖deriv ((Tantibar a)^[10]) x‖ < 1 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (localized_cusp_eventually_two_cycle_attracting hc hz hfix hd1 hd2)
  refine ⟨r, hr, fun a x y ha hx hy => h (y := (a, x, y)) ?_⟩
  simpa only [Prod.dist_eq] using max_lt ha (max_lt hx hy)

end Submission.Obl.localized_attachment_neutral_data
