import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.CubicPreparation
import Submission.Obl.localized_attachment_neutral_data.CubicRootIndex
import Submission.Obl.localized_attachment_neutral_data.CuspTwoCycle
import Submission.Obl.relative_characteristic_wake.EscapingRepelling
import Submission.Obl.relative_characteristic_wake.AccumulationParabolic

/-! Localized ordinary cusps are interior points of the Mandelbar set. -/

noncomputable section
open Complex Set Filter Topology Metric Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake

lemma tenth_return_repelling_of_not_mem {a w : ℂ} (ha : a ∉ Mandelbar)
    (hw : (Tantibar a)^[10] w = w) : 1 < ‖deriv ((Tantibar a)^[10]) w‖ := by
  have hr := periodic_repelling_of_not_mem ha (by norm_num : 0 < (10 : ℕ)) hw
  have he : (Tantibar a)^[20] = (Tantibar a)^[10] ∘ (Tantibar a)^[10] := by
    rw [show (20 : ℕ) = 10 + 10 by rfl, Function.iterate_add]
  have hd : deriv ((Tantibar a)^[20]) w = deriv ((Tantibar a)^[10]) w ^ 2 := by
    rw [he, deriv_comp w (differentiable_iterate_ten a _) (differentiable_iterate_ten a _), hw]
    ring
  change 1 < ‖deriv ((Tantibar a)^[20]) w‖ at hr
  rw [hd, norm_pow] at hr
  nlinarith [norm_nonneg (deriv ((Tantibar a)^[10]) w)]

lemma fifth_fixed_derivative_positive_of_not_mem {a w : ℂ} (ha : a ∉ Mandelbar)
    (hw : (Tantibar a)^[5] w = w) :
    ∃ l : ℝ, 0 < l ∧ deriv ((Tantibar a)^[10]) w - 1 = (l : ℂ) := by
  obtain ⟨d, hd⟩ := deriv_iterate_ten_of_five hw
  have hr := periodic_repelling_of_not_mem ha (by norm_num : 0 < (5 : ℕ)) hw
  have hp : 1 < ‖d‖ ^ 2 := by
    simpa only [show 2 * (5 : ℕ) = 10 by rfl, hd, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖d‖)] using hr
  refine ⟨‖d‖ ^ 2 - 1, by linarith, ?_⟩
  rw [hd, Complex.ofReal_sub, Complex.ofReal_one]

/-- A cubic cusp whose nearby genuine fifth-return two-cycles attract has a full
parameter neighborhood in the connectedness locus. -/
theorem cusp_mem_interior_of_two_cycle_attraction {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0)
    (hd3 : deriv (deriv (deriv ((Tantibar c)^[10]))) z ≠ 0)
    (hattr : ∃ r : ℝ, 0 < r ∧ ∀ a x y : ℂ,
      dist a c < r → dist x z < r → dist y z < r → x ≠ y →
      (Tantibar a)^[5] x = y → (Tantibar a)^[5] y = x →
      ‖deriv ((Tantibar a)^[10]) x‖ < 1) : c ∈ interior Mandelbar := by
  obtain ⟨A, B, C, U, θ, rP, hrP, hAc, hBc, hCc, hA0, hB0, hC0, hfactor, hunit⟩ :=
    exists_cubic_preparation c z hfix hd1 hd2 hd3
  obtain ⟨rT, hrT, hT⟩ := hattr
  have hgnear : ∀ᶠ v : ℂ × ℂ in 𝓝 (c, z), dist ((Tantibar v.1)^[5] v.2) z < rT := by
    have hev : ∀ᶠ w in 𝓝 ((Tantibar c)^[5] z), dist w z < rT := by
      rw [hfix]
      exact ball_mem_nhds z hrT
    exact (Submission.Obl.transit_gate_root_pair.continuous_five.continuousAt
      (x := (c, z))).eventually hev
  obtain ⟨rG, hrG, hG⟩ := Metric.eventually_nhds_iff.mp hgnear
  let ρ := min rP (min rT rG)
  have hρ : 0 < ρ := lt_min hrP (lt_min hrT hrG)
  have hρP : ρ ≤ rP := min_le_left _ _
  have hρT : ρ ≤ rT := (min_le_right _ _).trans (min_le_left _ _)
  have hρG : ρ ≤ rG := (min_le_right _ _).trans (min_le_right _ _)
  have hAp : ‖A c‖ < ρ ^ 3 / 4 := by rw [hA0, norm_zero]; positivity
  have hBp : ‖B c‖ < ρ ^ 2 / 4 := by rw [hB0, norm_zero]; positivity
  have hCp : ‖C c‖ < ρ / 4 := by rw [hC0, norm_zero]; positivity
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ball_mem_nhds c hρ,
    hAc.norm.eventually (eventually_lt_nhds hAp),
    hBc.norm.eventually (eventually_lt_nhds hBp),
    hCc.norm.eventually (eventually_lt_nhds hCp)] with a ha hA hB hC
  by_contra haM
  have haP : dist a c < rP := lt_of_lt_of_le ha hρP
  have haT : dist a c < rT := lt_of_lt_of_le ha hρT
  have haG : dist a c < rG := lt_of_lt_of_le ha hρG
  obtain ⟨s, t, u, hroots⟩ := exists_three_cubic_roots (A a) (B a) (C a)
  have hroot (v : ℂ) (hv : v = s ∨ v = t ∨ v = u) :
      v ^ 3 + C a * v ^ 2 + B a * v + A a = 0 := by
    rw [hroots]
    rcases hv with rfl | rfl | rfl <;> simp
  have hsmall (v : ℂ) (hv : v = s ∨ v = t ∨ v = u) : ‖v‖ < ρ :=
    cubic_root_norm_lt hρ hA hB hC (hroot v hv)
  have hdist (v : ℂ) : dist (z + v) z = ‖v‖ := by simp [dist_eq_norm]
  have hfixed (v : ℂ) (hv : v = s ∨ v = t ∨ v = u) :
      (Tantibar a)^[5] (z + v) = z + v := by
    have hwP : dist (z + v) z < rP := by rw [hdist]; exact (hsmall v hv).trans_le hρP
    have hwT : dist (z + v) z < rT := by rw [hdist]; exact (hsmall v hv).trans_le hρT
    have hwG : dist (z + v) z < rG := by rw [hdist]; exact (hsmall v hv).trans_le hρG
    have hF : (Tantibar a)^[10] (z + v) = z + v := by
      apply sub_eq_zero.mp
      rw [hfactor a (z + v) haP hwP]
      simpa only [add_sub_cancel_left, hroot v hv, mul_zero]
    have hgT : dist ((Tantibar a)^[5] (z + v)) z < rT := by
      apply hG (y := (a, z + v))
      simpa only [Prod.dist_eq] using max_lt haG hwG
    by_contra hn
    have hback : (Tantibar a)^[5] ((Tantibar a)^[5] (z + v)) = z + v := by
      simpa only [show (10 : ℕ) = 5 + 5 by rfl, Function.iterate_add_apply] using hF
    have hlt := hT a (z + v) ((Tantibar a)^[5] (z + v)) haT hwT hgT (Ne.symm hn) rfl hback
    exact (not_lt_of_gt (tenth_return_repelling_of_not_mem haM hF)) hlt
  have hpos (v : ℂ) (hv : v = s ∨ v = t ∨ v = u) :=
    fifth_fixed_derivative_positive_of_not_mem haM (hfixed v hv)
  have hU (v : ℂ) (hv : v = s ∨ v = t ∨ v = u) :
      0 < (θ * U a (z + v)).re ∧ DifferentiableAt ℂ (U a) (z + v) :=
    hunit a (z + v) haP (by rw [hdist]; exact (hsmall v hv).trans_le hρP)
  have hlocal (v : ℂ) (hv : v = s ∨ v = t ∨ v = u) :
      (fun w => (Tantibar a)^[10] w - w) =ᶠ[𝓝 (z + v)]
      (fun w => U a w * ((w - (z + s)) * (w - (z + t)) * (w - (z + u)))) := by
    filter_upwards [isOpen_ball.mem_nhds
      (show z + v ∈ ball z rP by rw [mem_ball, hdist]; exact (hsmall v hv).trans_le hρP)] with w hw
    rw [hfactor a w haP hw, hroots]
    congr 1 <;> ring
  obtain ⟨ls, hls, hs⟩ := hpos s (Or.inl rfl)
  obtain ⟨lt, hlt, ht⟩ := hpos t (Or.inr (Or.inl rfl))
  obtain ⟨lu, hlu, hu⟩ := hpos u (Or.inr (Or.inr rfl))
  have hds := deriv_of_eventually_unit_cubic (differentiable_iterate_ten a (z + s))
    (hU s (Or.inl rfl)).2 (hlocal s (Or.inl rfl))
  have hdt := deriv_of_eventually_unit_cubic (s := z + t) (t := z + s) (u := z + u)
    (differentiable_iterate_ten a (z + t)) (hU t (Or.inr (Or.inl rfl))).2
    ((hlocal t (Or.inr (Or.inl rfl))).mono fun w hw => hw.trans (by ring))
  have hdu := deriv_of_eventually_unit_cubic (s := z + u) (t := z + s) (u := z + t)
    (differentiable_iterate_ten a (z + u)) (hU u (Or.inr (Or.inr rfl))).2
    ((hlocal u (Or.inr (Or.inr rfl))).mono fun w hw => hw.trans (by ring))
  simp only [add_sub_add_left_eq_sub] at hds hdt hdu
  exact cubic_positive_derivatives_impossible (hds.symm.trans hs) (hdt.symm.trans ht)
    (hdu.symm.trans hu) hls hlt hlu (hU s (Or.inl rfl)).1
    (hU t (Or.inr (Or.inl rfl))).1 (hU u (Or.inr (Or.inr rfl))).1

theorem localized_cusp_mem_interior {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0) : c ∈ interior Mandelbar := by
  exact cusp_mem_interior_of_two_cycle_attraction hfix hd1 hd2
    (localized_neutral_third_derivative_ne_zero hc hz hfix
      (norm_jet_five_eq_one_of_neutral hfix hd1))
    (localized_cusp_two_cycle_attracting hc hz hfix hd1 hd2)

/-- A localized neutral fifth-return point approached by escaping parameters is simple. -/
theorem localized_neutral_simple_of_closure_compl {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hboundary : c ∈ closure Mandelbarᶜ) :
    deriv (deriv ((Tantibar c)^[10])) z ≠ 0 := by
  intro hd2
  have hi := localized_cusp_mem_interior hc hz hfix hd1 hd2
  rw [closure_compl] at hboundary
  exact hboundary hi

theorem localized_neutral_simple_of_frontier {c z : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hboundary : c ∈ frontier Mandelbar) :
    deriv (deriv ((Tantibar c)^[10])) z ≠ 0 := by
  apply localized_neutral_simple_of_closure_compl hc hz hfix hd1
  rw [closure_compl]
  exact hboundary.2

end Submission.Obl.localized_attachment_neutral_data
