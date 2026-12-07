import Submission.Port.RealIrreducible
import Submission.Obl.periodic_access_height_normalization.Attracting

/-!
# A standard repelling parametrization that absorbs backward orbits

We rerun the repelling half of the construction of `normalized_fatou_coordinates_five`
(the abstract Fatou theorem applied to the inverse branch of `f_c^5` in the coordinate
`kap` at infinity), keeping the specific parametrization `Ψ₀ ξ = kapInv a z (-(χr (-ξ)))`.
Besides the frozen repelling hypotheses `Rep c z Ψ₀ R₀` we prove that every backward orbit of
`f_c^10` converging to `z` (without landing on it) is eventually in `Ψ₀` of any left
half-plane. The setup follows `normalized_fatou_coordinates_five.main_theorem`.
-/

open Complex Filter Topology Set Function Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.periodic_access_height_normalization

open Submission.Obl.normalized_fatou_coordinates_five
open Submission.Obl.marked_parabolic_fatou_reflection
open Submission.Obl.continued_equator_contains_critical_tail

/-- `f_c^10` is injective near a fixed point where its derivative is `1`. -/
theorem return_locally_injective {c z : ℂ} (hd1 : deriv ((Tantibar c)^[10]) z = 1) :
    ∃ ε > 0, ∀ x y : ℂ, dist x z < ε → dist y z < ε →
      (Tantibar c)^[10] x = (Tantibar c)^[10] y → x = y := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  set P : ℂ[X] := (Q.map (starRingEnd ℂ)).comp Q with hPdef
  have hF : (Tantibar c)^[10] = fun w => P.eval w := iterate_ten_eq hQ
  have hs : HasStrictDerivAt (fun w => P.eval w) (P.derivative.eval z) z := P.hasStrictDerivAt z
  have hd : P.derivative.eval z = 1 := by
    rw [← hd1, hF, Polynomial.deriv]
  rw [hd] at hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hs.eventually_left_inverse one_ne_zero)
  refine ⟨ε, hε, fun x y hx hy hxy => ?_⟩
  rw [hF] at hxy
  have h1 := hball hx
  have h2 := hball hy
  simp only at h1 h2 hxy
  rw [← h1, ← h2, hxy]

/-- `f_c^10 = f_c^5 ∘ f_c^5`. -/
theorem iterate_ten_apply (c w : ℂ) :
    (Tantibar c)^[10] w = (Tantibar c)^[5] ((Tantibar c)^[5] w) := by
  rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply]

/-- A standard normalized repelling parametrization, absorbing all backward orbits of
`f_c^10` which converge to `z` without landing on it. -/
theorem standard_repelling {c z : ℂ} (hz5 : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ (Ψ₀ : ℂ → ℂ) (R₀ : ℝ), Rep c z Ψ₀ R₀ ∧
      ∀ s : ℕ → ℂ, (∀ n, (Tantibar c)^[10] (s (n + 1)) = s n) → Tendsto s atTop (𝓝 z) →
        (∀ n, s n ≠ z) → ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∃ ξ : ℂ, ξ.re < -M ∧ Ψ₀ ξ = s n := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hz : Q.eval z = conj z := by
    have h := hQ z
    rw [hz5] at h
    have h' := congrArg conj h
    rw [Complex.conj_conj] at h'
    exact h'.symm
  have hd1 := deriv_iterate_ten hQ hz
  have hd2 := deriv_deriv_iterate_ten hQ hz
  obtain ⟨K, hK, hT⟩ := taylor_bound Q z
  set q1 := Q.derivative.eval z with hq1def
  set q2 := Q.derivative.derivative.eval z / 2 with hq2def
  set q3 := (taylor z Q).coeff 3 with hq3def
  have hq1 : q1 * conj q1 = 1 := by rw [← h_d1, hd1]
  set a := conj q2 * q1 ^ 2 + conj q1 * q2 with hadef
  have ha0 : a ≠ 0 := by
    intro h0
    apply h_d2
    rw [hd2]
    have e2 : Q.derivative.derivative.eval z = 2 * q2 := by rw [hq2def]; ring
    rw [e2, map_mul, map_ofNat]
    rw [hadef] at h0
    linear_combination 2 * h0
  have hT' : ∀ h : ℂ, ‖h‖ ≤ 1 →
      ‖Q.eval (z + h) - (conj z + q1 * h + q2 * h ^ 2 + q3 * h ^ 3)‖ ≤ K * ‖h‖ ^ 4 := by
    intro h hh
    have := hT h hh
    rw [hz] at this
    exact this
  obtain ⟨R1, C, hR1, hC, hG0⟩ := G0_approx hq1 hadef ha0 hK hT'
  have hk : (a * conj q2 / conj a ^ 2).re = 1 / 2 := k_re hq1 hadef ha0
  set k := a * conj q2 / conj a ^ 2 with hkdef
  set e := k ^ 2 - a * conj q3 / conj a ^ 3 with hedef
  have hq1ne : Q.derivative.eval z ≠ 0 := by
    intro h
    have h' : q1 = 0 := h
    rw [h', zero_mul] at hq1
    exact zero_ne_one hq1
  obtain ⟨Qi, ε, hε, hQiz, hQi, hQit⟩ := exists_local_inverse Q z hq1ne
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hR1pos : 0 < R1 := by linarith
  obtain ⟨δ, hδ, hδQi⟩ := Metric.tendsto_nhds_nhds.1 hQit (1 / (‖a‖ * R1)) (by positivity)
  set ρ := min ε δ with hρ
  have hρpos : 0 < ρ := lt_min hε hδ
  have hloc : ∀ v : ℂ, 2 / (‖a‖ * ρ) ≤ ‖v‖ →
      v ≠ 0 ∧ Q.eval (Qi (conj (kapInv a z v))) = conj (kapInv a z v) ∧
      DifferentiableAt ℂ Qi (conj (kapInv a z v)) ∧ Qi (conj (kapInv a z v)) ≠ z ∧
      R1 ≤ ‖kap a z (Qi (conj (kapInv a z v)))‖ := by
    intro v hv
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
    have hv0 : v ≠ 0 := norm_pos_iff.1 hvpos
    have hw : ‖kapInv a z v - z‖ < ρ := by
      rw [norm_kapInv_sub, div_lt_iff₀ (by positivity)]
      have h2 : 2 ≤ ‖a‖ * ρ * ‖v‖ := by
        have := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ ‖a‖ * ρ)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    have hw' : ‖conj (kapInv a z v) - Q.eval z‖ < ρ := by
      rw [hz, ← map_sub, Complex.norm_conj]
      exact hw
    obtain ⟨hQQ, hQd⟩ := hQi _ (lt_of_lt_of_le hw' (min_le_left _ _))
    have hne : Qi (conj (kapInv a z v)) ≠ z := by
      intro h
      rw [h, hz] at hQQ
      have h' := congrArg conj hQQ
      simp only [Complex.conj_conj] at h'
      exact kapInv_ne ha0 hv0 h'.symm
    have hdist : ‖Qi (conj (kapInv a z v)) - z‖ < 1 / (‖a‖ * R1) := by
      have := hδQi (x := conj (kapInv a z v))
        (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (min_le_right _ _))
      rwa [dist_eq_norm] at this
    refine ⟨hv0, hQQ, hQd, hne, ?_⟩
    rw [norm_kap]
    have hpos : 0 < ‖Qi (conj (kapInv a z v)) - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hdist
    nlinarith
  set R1' := 2 / (‖a‖ * ρ) with hR1'
  set H : ℂ → ℂ := fun v => kap a z (Qi (conj (kapInv a z v))) with hH
  have hHinv : ∀ v : ℂ, R1' ≤ ‖v‖ →
      (fun u => kap a z (conj (Q.eval (kapInv a z u)))) (H v) = v ∧ R1 ≤ ‖H v‖ := by
    intro v hv
    obtain ⟨hv0, hQQ, -, hne, hR⟩ := hloc v hv
    refine ⟨?_, hR⟩
    simp only [hH]
    rw [kapInv_kap ha0 hne, hQQ, Complex.conj_conj, kap_kapInv ha0 hv0]
  obtain ⟨R2, C2, hR2', hR2, hC2, hHa⟩ :=
    inverse_approx (G := fun u => kap a z (conj (Q.eval (kapInv a z u)))) (H := H) hR1 hC
      (fun u hu => (hG0 u hu).2) hHinv
  set Gr : ℂ → ℂ := fun u => -(H (-u)) with hGr
  have hGra : ∀ u : ℂ, R2 ≤ ‖u‖ →
      ‖Gr u - (conj u + conj k + (-conj e) / conj u)‖ ≤ C2 / ‖u‖ ^ 2 := by
    intro u hu
    have h1 := hHa (-u) (by rwa [norm_neg])
    rw [norm_neg] at h1
    have : Gr u - (conj u + conj k + (-conj e) / conj u) =
        -(H (-u) - (conj (-u) - conj k - conj e / conj (-u))) := by
      simp only [hGr, map_neg]
      ring
    rw [this, norm_neg]
    exact h1
  have hkr : (conj k).re = 1 / 2 := by rw [Complex.conj_re]; exact hk
  have hGrd : ∀ u : ℂ, R2 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (Gr v)) u := by
    intro u hu
    obtain ⟨hv0, -, hQd, hne, -⟩ := hloc (-u) (by rw [norm_neg]; linarith)
    have h1 := H_diff ha0 hv0 hQd hne
    have h2 : DifferentiableAt ℂ
        (fun v => conj (kap a z (Qi (conj (kapInv a z (-v)))))) u :=
      h1.comp u differentiableAt_id.neg
    have h3 := h2.neg
    convert h3 using 1
    funext v
    simp only [hGr, hH, map_neg, Pi.neg_apply]
  obtain ⟨Pr, φr, χr, R₀r, hPr⟩ := fatou_abstract (G := Gr) hkr hR2 hC2 hGra hGrd
  obtain ⟨hPo, hPc, hPn, hPm, hPorb, hPseq, hφd, hφi, hφG, hχ, hχd, hχt⟩ := hPr
  -- facts used for both conclusions
  have hfar : ∀ u ∈ Pr, R1' ≤ ‖-u‖ := by
    intro u hu
    rw [norm_neg]
    exact hR2'.trans (hPn u hu).le
  have hχ0 : ∀ ξ : ℂ, R₀r < ξ.re → -(χr ξ) ≠ 0 := fun ξ hξ =>
    (hloc _ (hfar _ (hχ ξ hξ).1)).1
  have hopen : IsOpen {ξ : ℂ | R₀r < ξ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hneg : ∀ ξ : ℂ, ξ.re < -R₀r → R₀r < (-ξ).re := by
    intro ξ hξ
    rw [Complex.neg_re]
    linarith
  have hφ2 : ∀ u ∈ Pr, φr (Gr (Gr u)) = φr u + 1 := by
    intro u hu
    rw [hφG _ (hPm hu), hφG _ hu]
    simp only [map_add, map_div₀, map_one, map_ofNat, conj_conj]
    ring
  refine ⟨fun ξ => kapInv a z (-(χr (-ξ))), R₀r, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- holomorphy
    intro ξ hξ
    have hξ' := hneg ξ hξ
    have h1 : DifferentiableAt ℂ χr (-ξ) := hχd.differentiableAt (hopen.mem_nhds hξ')
    have h2 : DifferentiableAt ℂ (fun ξ => -(χr (-ξ))) ξ :=
      (h1.comp ξ differentiableAt_id.neg).neg
    exact ((differentiableAt_kapInv (hχ0 _ hξ')).comp ξ h2).differentiableWithinAt
  · -- injectivity
    intro ξ1 h1 ξ2 h2 heq
    have h1' := hneg ξ1 h1
    have h2' := hneg ξ2 h2
    have h3 : -(χr (-ξ1)) = -(χr (-ξ2)) := kapInv_injOn ha0 (hχ0 _ h1') (hχ0 _ h2') heq
    have h4 := congrArg φr (neg_inj.1 h3)
    rw [(hχ _ h1').2, (hχ _ h2').2] at h4
    exact neg_inj.1 h4
  · -- the functional equation
    intro ζ hζ
    have hη : R₀r < (-(conj ζ + 1 / 2)).re := by
      simp only [Complex.neg_re, Complex.add_re, Complex.conj_re]
      norm_num
      linarith
    have hζ' : R₀r < (-ζ).re := by
      rw [Complex.neg_re]
      linarith
    obtain ⟨hvP, hφv⟩ := hχ _ hη
    set v := χr (-(conj ζ + 1 / 2)) with hv
    have hφGv : φr (Gr v) = -ζ := by
      rw [hφG v hvP, hφv]
      simp only [map_neg, map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
      ring
    obtain ⟨hζP, hφζ⟩ := hχ _ hζ'
    have heq : Gr v = χr (-ζ) := hφi (hPm hvP) hζP (hφGv.trans hφζ.symm)
    obtain ⟨hv0, hQQ, -, hne, -⟩ := hloc (-v) (hfar v hvP)
    show (Tantibar c)^[5] (kapInv a z (-(χr (-ζ)))) = kapInv a z (-(χr (-(conj ζ + 1 / 2))))
    rw [← hv, ← heq]
    have : -(Gr v) = kap a z (Qi (conj (kapInv a z (-v)))) := by simp only [hGr, hH, neg_neg]
    rw [this, kapInv_kap ha0 hne, hQ, hQQ, Complex.conj_conj]
  · -- `Ψ₀` tends to `z` at `∞`
    have h1 : Tendsto (fun ξ : ℂ => -ξ) (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R₀r})
        (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | R₀r < ξ.re}) := by
      refine Tendsto.inf ?_ ?_
      · exact tendsto_cocompact_neg tendsto_id
      · exact tendsto_principal_principal.2 (fun ξ hξ => hneg ξ hξ)
    have h2 : Tendsto (fun ξ : ℂ => -(χr (-ξ))) (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R₀r})
        (cocompact ℂ) :=
      tendsto_cocompact_neg (hχt.comp h1)
    exact (tendsto_kapInv ha0).comp h2
  · -- absorption of backward orbits
    intro s hs hst hsn M
    -- the local inverse of `f_c^5`
    set ginv : ℂ → ℂ := fun y => Qi (conj y) with hginv
    have hginvt : Tendsto ginv (𝓝 z) (𝓝 z) := by
      have h1 : Tendsto (fun y : ℂ => conj y) (𝓝 z) (𝓝 (Q.eval z)) := by
        rw [hz]
        exact (Complex.continuous_conj.tendsto z)
      exact hQit.comp h1
    have hginv_right : ∀ y : ℂ, ‖y - z‖ < ε → (Tantibar c)^[5] (ginv y) = y := by
      intro y hy
      have hy' : ‖conj y - Q.eval z‖ < ε := by
        rw [hz, ← map_sub, Complex.norm_conj]
        exact hy
      rw [hQ, hginv]
      simp only
      rw [(hQi _ hy').1, Complex.conj_conj]
    have hnear : ∀ {t : ℕ → ℂ}, Tendsto t atTop (𝓝 z) → ∀ᶠ n in atTop, ‖t n - z‖ < ε := by
      intro t ht
      have := (Metric.tendsto_nhds.1 ht) ε hε
      exact this.mono fun n hn => by rwa [dist_eq_norm] at hn
    set y : ℕ → ℂ := fun n => ginv (s n) with hy
    set x : ℕ → ℂ := fun n => ginv (y n) with hx
    have hyt : Tendsto y atTop (𝓝 z) := hginvt.comp hst
    have hxt : Tendsto x atTop (𝓝 z) := hginvt.comp hyt
    have hs1t : Tendsto (fun n => s (n + 1)) atTop (𝓝 z) :=
      hst.comp (tendsto_add_atTop_nat 1)
    obtain ⟨ε', hε', hinj⟩ := return_locally_injective h_d1
    have hnear' : ∀ {t : ℕ → ℂ}, Tendsto t atTop (𝓝 z) → ∀ᶠ n in atTop, dist (t n) z < ε' :=
      fun ht => (Metric.tendsto_nhds.1 ht) ε' hε'
    -- eventually the two-step local inverse of `s n` is `s (n + 1)`
    have hstepx : ∀ᶠ n in atTop, x n = s (n + 1) ∧ y n ≠ z := by
      filter_upwards [hnear hst, hnear hyt, hnear' hxt, hnear' hs1t] with n h1 h2 h3 h4
      have hgy : (Tantibar c)^[5] (y n) = s n := hginv_right _ h1
      have hgx : (Tantibar c)^[5] (x n) = y n := hginv_right _ h2
      have hyz : y n ≠ z := by
        intro h
        apply hsn n
        rw [← hgy, h, hz5]
      refine ⟨hinj _ _ h3 h4 ?_, hyz⟩
      rw [iterate_ten_apply, hgx, hgy, hs n]
    -- the coordinate `v n = -kap (s n)` is an escaping orbit of `Gr ∘ Gr`
    set v : ℕ → ℂ := fun n => -(kap a z (s n)) with hvdef
    have hvt : Tendsto v atTop (cocompact ℂ) := by
      have h1 : Tendsto s atTop (𝓝[≠] z) :=
        tendsto_nhdsWithin_iff.mpr ⟨hst, Eventually.of_forall hsn⟩
      exact tendsto_cocompact_neg ((tendsto_kap ha0).comp h1)
    have hvstep : ∀ᶠ n in atTop, v (n + 1) = Gr (Gr (v n)) := by
      filter_upwards [hstepx] with n hn
      obtain ⟨hxs, hyz⟩ := hn
      have e1 : Gr (v n) = -(kap a z (y n)) := by
        simp only [hGr, hH, hvdef, neg_neg, kapInv_kap ha0 (hsn n), hy, hginv]
      rw [e1]
      simp only [hGr, hH, hvdef, neg_neg, kapInv_kap ha0 hyz]
      rw [← hxs]
    have hvP := hPseq v hvstep hvt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hvP.and hvstep)
    have hgrow : ∀ j : ℕ, φr (v (N + j)) = φr (v N) + j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        obtain ⟨hmem, hst'⟩ := hN (N + j) (Nat.le_add_right _ _)
        rw [show N + (j + 1) = N + j + 1 by omega, hst', hφ2 _ hmem, ih]
        push_cast
        ring
    obtain ⟨J, hJ⟩ := exists_nat_gt (max R₀r M - (φr (v N)).re)
    filter_upwards [eventually_ge_atTop (N + J)] with n hn
    have hNn : N ≤ n := by omega
    obtain ⟨hmem, -⟩ := hN n hNn
    have hre : max R₀r M < (φr (v n)).re := by
      have hg := hgrow (n - N)
      rw [Nat.add_sub_cancel' hNn] at hg
      rw [hg, add_re, natCast_re]
      have : (J : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (show J ≤ n - N by omega)
      linarith
    have hR : R₀r < (φr (v n)).re := lt_of_le_of_lt (le_max_left _ _) hre
    have hM : M < (φr (v n)).re := lt_of_le_of_lt (le_max_right _ _) hre
    refine ⟨-(φr (v n)), by rw [neg_re]; linarith, ?_⟩
    obtain ⟨hχP, hχφ⟩ := hχ _ hR
    have hback : χr (φr (v n)) = v n := hφi hχP hmem hχφ
    show kapInv a z (-(χr (-(-(φr (v n)))))) = s n
    rw [neg_neg, hback, hvdef]
    simp only [neg_neg]
    exact kapInv_kap ha0 (hsn n)

end Submission.Obl.periodic_access_height_normalization
