import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.CuspInterior

/-! Transport of cusp degeneracy around the periodic orbit. -/

open Complex Function Set
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake

lemma first_jet (c w : ℂ) : jet c w 1 = ⟨Tantibar c w, 2 * conj w, 1⟩ := by
  simp [jet, Tantibar]

lemma tenth_derivative_at_critical (c : ℂ) : deriv ((Tantibar c)^[10]) 0 = 0 := by
  rw [deriv_ten, show (10 : ℕ) = 1 + 9 by rfl, jet_slope_add, first_jet]
  simp [Function.iterate_succ_apply]

lemma neutral_tenth_derivative_next {c z : ℂ}
    (hfix : (Tantibar c)^[10] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1) :
    deriv ((Tantibar c)^[10]) (Tantibar c z) = 1 := by
  have hz : z ≠ 0 := by
    intro he
    rw [he, tenth_derivative_at_critical] at hd
    exact zero_ne_one hd
  have hn : 2 * conj z ≠ 0 := mul_ne_zero (by norm_num) ((map_ne_zero (starRingEnd ℂ)).mpr hz)
  have he := (jet_slope_add c z 10 1).symm.trans (jet_slope_add c z 1 10)
  simp only [jet_value, hfix, first_jet, Function.iterate_one, Function.iterate_succ_apply,
    Function.iterate_zero_apply, Complex.conj_conj] at he
  rw [deriv_ten] at hd ⊢
  rw [hd, map_one, mul_one] at he
  apply mul_right_cancel₀ hn
  simpa only [one_mul] using he.symm

lemma cusp_zero_next_iff {c z : ℂ}
    (hfix : (Tantibar c)^[10] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1) :
    deriv (deriv ((Tantibar c)^[10])) (Tantibar c z) = 0 ↔
      deriv (deriv ((Tantibar c)^[10])) z = 0 := by
  have hz : z ≠ 0 := by
    intro he
    rw [he, tenth_derivative_at_critical] at hd
    exact zero_ne_one hd
  have hn : 2 * conj z ≠ 0 := mul_ne_zero (by norm_num) ((map_ne_zero (starRingEnd ℂ)).mpr hz)
  have hd' := neutral_tenth_derivative_next hfix hd
  have he := (quadratic_jet_add c z 10 1).symm.trans (quadratic_jet_add c z 1 10)
  simp only [hfix, first_jet, Function.iterate_one, Function.iterate_succ_apply,
    Function.iterate_zero_apply, Complex.conj_conj] at he
  rw [deriv_ten] at hd hd'
  simp only [hd, hd', map_one, one_pow, one_mul, mul_one] at he
  have hrel : (2 * conj z) * (jet c (Tantibar c z) 10).b = conj (jet c z 10).b := by
    apply mul_left_cancel₀ hn
    linear_combination -he
  have hb : (jet c (Tantibar c z) 10).b = 0 ↔ (jet c z 10).b = 0 := by
    constructor
    · intro hb
      have hh : conj (jet c z 10).b = 0 := by rw [← hrel, hb, mul_zero]
      simpa only [map_zero, Complex.conj_conj] using congrArg (starRingEnd ℂ) hh
    · intro hb
      have hh : (2 * conj z) * (jet c (Tantibar c z) 10).b = 0 := by rw [hrel, hb, map_zero]
      exact (mul_eq_zero.mp hh).resolve_left hn
  simpa only [deriv_deriv_ten, mul_eq_zero, show (2 : ℂ) ≠ 0 by norm_num, false_or] using hb

lemma neutral_tenth_derivative_on_orbit {c z : ℂ}
    (hfix : (Tantibar c)^[10] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1) (n : ℕ) :
    deriv ((Tantibar c)^[10]) ((Tantibar c)^[n] z) = 1 := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply neutral_tenth_derivative_next _ ih
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]

lemma cusp_zero_on_orbit_iff {c z : ℂ}
    (hfix : (Tantibar c)^[10] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1) (n : ℕ) :
    deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[n] z) = 0 ↔
      deriv (deriv ((Tantibar c)^[10])) z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hpn : (Tantibar c)^[10] ((Tantibar c)^[n] z) = (Tantibar c)^[n] z := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]
      exact (cusp_zero_next_iff hpn (neutral_tenth_derivative_on_orbit hfix hd n)).trans ih

theorem localized_cycle_simple_of_closure_compl {c z : ℂ} (n : ℕ)
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖(Tantibar c)^[n] z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hboundary : c ∈ closure Mandelbarᶜ) :
    deriv (deriv ((Tantibar c)^[10])) z ≠ 0 := by
  have h10 : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 by rfl, Function.iterate_add_apply, hfix, hfix]
  have h5n : (Tantibar c)^[5] ((Tantibar c)^[n] z) = (Tantibar c)^[n] z := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]
  have hn := localized_neutral_simple_of_closure_compl hc hz h5n
    (neutral_tenth_derivative_on_orbit h10 hd n) hboundary
  exact mt (cusp_zero_on_orbit_iff h10 hd n).mpr hn

theorem localized_cycle_cusp_mem_interior {c z : ℂ} (n : ℕ)
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖(Tantibar c)^[n] z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hdd : deriv (deriv ((Tantibar c)^[10])) z = 0) : c ∈ interior Mandelbar := by
  have h10 : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 by rfl, Function.iterate_add_apply, hfix, hfix]
  have h5n : (Tantibar c)^[5] ((Tantibar c)^[n] z) = (Tantibar c)^[n] z := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]
  exact localized_cusp_mem_interior hc hz h5n (neutral_tenth_derivative_on_orbit h10 hd n)
    ((cusp_zero_on_orbit_iff h10 hd n).mpr hdd)

end Submission.Obl.localized_attachment_neutral_data
