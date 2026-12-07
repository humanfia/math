import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Main
import Submission.Obl.marked_parabolic_fatou_reflection.Setup

open Complex Polynomial Filter Topology
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_attracting_asymptotics

open normalized_fatou_coordinates_five marked_parabolic_fatou_reflection

lemma taylor_three (P : ℂ[X]) (z : ℂ) :
    (taylor z P).coeff 3 = P.derivative.derivative.derivative.eval z / 6 := by
  have h := congrArg (fun f => f P) (factorial_smul_hasseDeriv (R := ℂ) (k := 3))
  simp only [LinearMap.smul_apply, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id] at h
  rw [taylor_coeff, ← h]
  norm_num

lemma third_derivative_return {c z : ℂ} {Q : ℂ[X]}
    (hQ : ∀ w, (Tantibar c)^[5] w = conj (Q.eval w))
    (hz : Q.eval z = conj z) :
    deriv (deriv (deriv ((Tantibar c)^[10]))) z =
      conj (Q.derivative.derivative.derivative.eval z) * Q.derivative.eval z ^ 3 +
      3 * conj (Q.derivative.derivative.eval z) * Q.derivative.eval z *
        Q.derivative.derivative.eval z +
      conj (Q.derivative.eval z) * Q.derivative.derivative.derivative.eval z := by
  have hder (P : ℂ[X]) : deriv (fun w => P.eval w) = fun w => P.derivative.eval w := by
    funext w
    exact P.deriv
  rw [iterate_ten_eq hQ, hder, hder, hder]
  simp only [derivative_comp, derivative_mul, derivative_add, derivative_map,
    eval_add, eval_mul, eval_comp, hz, eval_map, eval₂_at_apply]
  ring

lemma coefficient_identity {r t v a : ℂ} (hr : r * conj r = 1)
    (ha : a = conj t * r ^ 2 + conj r * t) (ha0 : a ≠ 0) :
    let k := a * conj t / conj a ^ 2
    let e := k ^ 2 - a * conj v / conj a ^ 3
    (bcoef e : ℂ) = 1 -
      (conj v * r ^ 3 + 2 * conj t * r * t + conj r * v) / a ^ 2 := by
  dsimp only
  have hca : conj a = a * conj r := by
    rw [ha]
    simp only [map_add, map_mul, map_pow, conj_conj]
    linear_combination (-(conj t * r)) * hr
  have hr0 : conj r ≠ 0 := by
    intro h
    simp [h] at hr
  have hk : a * conj t / conj a ^ 2 = conj t * r ^ 2 / a := by
    rw [hca]
    field_simp
    linear_combination (-(conj t * (r * conj r + 1))) * hr
  have he : a * conj v / conj a ^ 3 = conj v * r ^ 3 / a ^ 2 := by
    rw [hca]
    field_simp
    linear_combination (-(conj v * ((r * conj r) ^ 2 + r * conj r + 1))) * hr
  rw [show ∀ e : ℂ, (bcoef e : ℂ) = e + conj e by
    intro e
    simp [bcoef, Complex.add_conj, ofReal_mul]]
  rw [hk, he]
  simp only [map_sub, map_div₀, map_pow, map_mul, conj_conj]
  rw [hca]
  field_simp
  rw [ha]
  linear_combination (-2 * r * conj t * t) * hr

/-- Normalize the odd return while retaining the two coefficients in the statement. -/
lemma normalized_model {c z q β : ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hqdef : q = deriv (deriv ((Tantibar c)^[10])) z / 2)
    (hβdef : β = 1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * q ^ 2)) :
    q ≠ 0 ∧ ∃ s e : ℂ, ∃ R1 C : ℝ, β = (bcoef e : ℂ) ∧
      FatouHyp (fun u => coord q z s ((Tantibar c)^[5] (uncoord q z s u))) e R1 C := by
  have hq : q ≠ 0 := hqdef ▸ div_ne_zero hd2 (by norm_num)
  refine ⟨hq, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hQz : Q.eval z = conj z := by
    simpa only [conj_conj] using congrArg conj ((hQ z).symm.trans hz)
  let r := Q.derivative.eval z
  let t := Q.derivative.derivative.eval z / 2
  let v := (taylor z Q).coeff 3
  have hr : r * conj r = 1 := (deriv_iterate_ten hQ hQz).symm.trans hd1
  have hq' : q = conj t * r ^ 2 + conj r * t := by
    rw [hqdef, deriv_deriv_iterate_ten hQ hQz]
    simp only [t, r, map_div₀, map_ofNat]
    ring
  let k := q * conj t / conj q ^ 2
  let e := k ^ 2 - q * conj v / conj q ^ 3
  have hβ : β = (bcoef e : ℂ) := by
    rw [hβdef, coefficient_identity hr hq' hq, third_derivative_return hQ hQz]
    dsimp only [v, r, t]
    rw [taylor_three]
    simp only [map_div₀, map_ofNat]
    ring
  obtain ⟨K, hK, hT⟩ := taylor_bound Q z
  rw [hQz] at hT
  obtain ⟨R0, C0, hR0, hC0, hG⟩ := G0_approx hr hq' hq hK hT
  have hdiff : ∀ u : ℂ, R0 < ‖u‖ →
      DifferentiableAt ℂ (fun v => conj (kap q z (conj (Q.eval (kapInv q z v))))) u := by
    intro u hu
    exact G0_diff hq (norm_pos_iff.mp (by linarith)) (hG u hu.le).1
  obtain ⟨R1, C, _, hF⟩ := fatouHyp_shift (k_re hr hq' hq) hR0 hC0
    (fun u hu => (hG u hu).2) hdiff
  refine ⟨(k.im / 2 : ℝ) * I, e, R1, C, hβ, ?_⟩
  simpa only [coord, uncoord, hQ, k, e] using hF

end Submission.Obl.transit_attracting_asymptotics
