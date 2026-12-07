import Submission.Port.RealIrreducible
import Submission.Obl.transit_repelling_asymptotics.Expansion

/-!
# The antiholomorphic local inverse at the parabolic point

`g = f_c^5 = conj ∘ Q`. In the flipped coordinate `v = -kap a z w` the local inverse of `g` is
`Gr v = -kap (Qi (conj (kapInv (-v))))`, where `Qi` is a two-sided local inverse of `Q` at `z`.
`Gr` has the expansion `conj v + k + e / conj v + O(|v|⁻²)` with `Re k = 1/2` and
`bcoef e = -β`, it is injective far out, and it inverts `g` on points near `z`.
-/

open Polynomial Filter Topology Set Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_repelling_asymptotics

open Submission.Obl.normalized_fatou_coordinates_five

/-- A two-sided holomorphic local inverse of a polynomial at a point where its derivative is
nonzero. -/
theorem exists_local_inverse_two_sided (Q : ℂ[X]) (z : ℂ) (hq1 : Q.derivative.eval z ≠ 0) :
    ∃ (Qi : ℂ → ℂ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      (∀ v : ℂ, ‖v - Q.eval z‖ < ε → Q.eval (Qi v) = v ∧ DifferentiableAt ℂ Qi v) ∧
      (∀ x : ℂ, ‖x - z‖ < δ → Qi (Q.eval x) = x) ∧
      Tendsto Qi (𝓝 (Q.eval z)) (𝓝 z) := by
  have hA : AnalyticAt ℂ (fun x => Q.eval x) z :=
    AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)
  have hd : deriv (fun x => Q.eval x) z ≠ 0 := by rwa [Polynomial.deriv]
  have hAi := hA.analyticAt_localInverse hd
  set Qi := hA.hasStrictDerivAt.localInverse _ _ _ hd
  have h0 : Qi (Q.eval z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have hev : ∀ᶠ v in 𝓝 (Q.eval z), Q.eval (Qi v) = v ∧ DifferentiableAt ℂ Qi v :=
    (hA.hasStrictDerivAt.eventually_right_inverse hd).and
      (hAi.eventually_analyticAt.mono fun v hv => hv.differentiableAt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hleft : ∀ᶠ x in 𝓝 z, Qi (Q.eval x) = x :=
    hA.hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨δ, hδ, hball'⟩ := Metric.eventually_nhds_iff.mp hleft
  refine ⟨Qi, ε, δ, hε, hδ, fun v hv => hball (by rwa [dist_eq_norm]),
    fun x hx => hball' (by rwa [dist_eq_norm]), ?_⟩
  have hc := hAi.continuousAt
  rw [ContinuousAt, h0] at hc
  exact hc

/-- The forward normalized map at the parabolic point, with its coefficient `bcoef e = β`. -/
theorem forward_setup {c z a : ℂ} (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ha : a = deriv (deriv ((Tantibar c)^[10])) z / 2) :
    ∃ (Q : ℂ[X]) (k e : ℂ) (R1 C : ℝ), (∀ w, (Tantibar c)^[5] w = conj (Q.eval w)) ∧
      Q.eval z = conj z ∧ Q.derivative.eval z ≠ 0 ∧ a ≠ 0 ∧ k.re = 1 / 2 ∧ 1 ≤ R1 ∧ 0 ≤ C ∧
      (∀ u : ℂ, R1 ≤ ‖u‖ → conj (Q.eval (kapInv a z u)) ≠ z ∧
        ‖kap a z (conj (Q.eval (kapInv a z u))) - (conj u + k + e / conj u)‖ ≤
          C / ‖u‖ ^ 2) ∧
      (bcoef e : ℂ) = 1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * a ^ 2) := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hQz : Q.eval z = conj z := by
    simpa only [Complex.conj_conj] using congrArg conj ((hQ z).symm.trans h_fix)
  have hlin : Q.derivative.eval z * conj (Q.derivative.eval z) = 1 := by
    rw [← deriv_iterate_ten hQ hQz, h_d1]
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h_d2 (by norm_num)
  have hquad : a = conj (Q.derivative.derivative.eval z / 2) * Q.derivative.eval z ^ 2 +
      conj (Q.derivative.eval z) * (Q.derivative.derivative.eval z / 2) := by
    rw [ha, deriv_deriv_iterate_ten hQ hQz]
    simp only [map_div₀, map_ofNat]
    ring
  obtain ⟨K, hK, htaylor⟩ := taylor_bound Q z
  rw [hQz] at htaylor
  obtain ⟨R0, C0, hR0, hC0, happrox⟩ := G0_approx hlin hquad ha0 hK htaylor
  have hq1 : Q.derivative.eval z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hlin
    exact zero_ne_one hlin
  refine ⟨Q, _, _, R0, C0, hQ, hQz, hq1, ha0, k_re hlin hquad ha0, hR0, hC0, happrox, ?_⟩
  refine bcoef_eq_beta (G0 := fun u => kap a z (conj (Q.eval (kapInv a z u)))) h_fix h_d1 ha ha0
    (fun u => by rw [hQ]) (k_re hlin hquad ha0) hR0 hC0 (fun u hu => ?_)
    (fun u hu => (happrox u hu).2) (fun u hu => ?_)
  · rw [hQ]
    exact (happrox u hu).1
  · have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu
      linarith
    exact G0_diff ha0 hu0 (happrox u hu.le).1

/-- The repelling map `Gr` in the flipped coordinate. -/
theorem repelling_setup {c z a : ℂ} (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ha : a = deriv (deriv ((Tantibar c)^[10])) z / 2) :
    ∃ (Gr : ℂ → ℂ) (k e : ℂ) (R2 C2 δ : ℝ), a ≠ 0 ∧ k.re = 1 / 2 ∧ 1 ≤ R2 ∧ 0 ≤ C2 ∧ 0 < δ ∧
      (∀ u : ℂ, R2 ≤ ‖u‖ → ‖Gr u - (conj u + k + e / conj u)‖ ≤ C2 / ‖u‖ ^ 2) ∧
      (∀ u : ℂ, R2 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (Gr v)) u) ∧
      (∀ u₁ u₂ : ℂ, R2 ≤ ‖u₁‖ → R2 ≤ ‖u₂‖ → Gr u₁ = Gr u₂ → u₁ = u₂) ∧
      (∀ y y' : ℂ, y ≠ z → ‖y' - z‖ < δ → (Tantibar c)^[5] y' = y →
        Gr (-kap a z y) = -kap a z y') ∧
      (bcoef e : ℂ) = -(1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * a ^ 2)) := by
  obtain ⟨Q, k, e, R1, C, hQ, hQz, hq1ne, ha0, hk, hR1, hC, happrox, hβ⟩ :=
    forward_setup h_fix h_d1 h_d2 ha
  obtain ⟨Qi, ε, δ, hε, hδ, hQi, hleft, hQit⟩ := exists_local_inverse_two_sided Q z hq1ne
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hR1pos : 0 < R1 := by linarith
  obtain ⟨δ', hδ', hδQi⟩ := Metric.tendsto_nhds_nhds.1 hQit (1 / (‖a‖ * R1)) (by positivity)
  set ρ := min ε δ' with hρ
  have hρpos : 0 < ρ := lt_min hε hδ'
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
      rw [hQz, ← map_sub, Complex.norm_conj]
      exact hw
    obtain ⟨hQQ, hQd⟩ := hQi _ (lt_of_lt_of_le hw' (min_le_left _ _))
    have hne : Qi (conj (kapInv a z v)) ≠ z := by
      intro h
      rw [h, hQz] at hQQ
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
      (fun u hu => (happrox u hu).2) hHinv
  set Gr : ℂ → ℂ := fun u => -(H (-u)) with hGr
  refine ⟨Gr, conj k, -conj e, R2, C2, δ, ha0, by rw [Complex.conj_re]; exact hk, hR2, hC2, hδ,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h1 := hHa (-u) (by rwa [norm_neg])
    rw [norm_neg] at h1
    have : Gr u - (conj u + conj k + (-conj e) / conj u) =
        -(H (-u) - (conj (-u) - conj k - conj e / conj (-u))) := by
      simp only [hGr, map_neg]
      ring
    rw [this, norm_neg]
    exact h1
  · intro u hu
    obtain ⟨hv0, -, hQd, hne, -⟩ := hloc (-u) (by rw [norm_neg]; linarith)
    have h1 := H_diff ha0 hv0 hQd hne
    have h2 : DifferentiableAt ℂ
        (fun v => conj (kap a z (Qi (conj (kapInv a z (-v)))))) u :=
      h1.comp u differentiableAt_id.neg
    have h3 := h2.neg
    convert h3 using 1
    funext v
    simp only [hGr, hH, map_neg, Pi.neg_apply]
  · intro u₁ u₂ hu₁ hu₂ heq
    obtain ⟨hv1, hQQ1, -, hne1, -⟩ := hloc (-u₁) (by rw [norm_neg]; linarith)
    obtain ⟨hv2, hQQ2, -, hne2, -⟩ := hloc (-u₂) (by rw [norm_neg]; linarith)
    have h1 : H (-u₁) = H (-u₂) := neg_inj.mp heq
    have h2 : Qi (conj (kapInv a z (-u₁))) = Qi (conj (kapInv a z (-u₂))) :=
      kap_injOn ha0 hne1 hne2 h1
    have h3 : conj (kapInv a z (-u₁)) = conj (kapInv a z (-u₂)) := by
      rw [← hQQ1, ← hQQ2, h2]
    have h4 : kapInv a z (-u₁) = kapInv a z (-u₂) := by
      simpa only [Complex.conj_conj] using congrArg conj h3
    exact neg_inj.mp (kapInv_injOn ha0 hv1 hv2 h4)
  · intro y y' hy hy' hgy
    show -(H (-(-kap a z y))) = -kap a z y'
    rw [neg_neg]
    simp only [hH]
    rw [kapInv_kap ha0 hy, ← hgy, hQ, Complex.conj_conj, hleft y' hy']
  · simp only [bcoef, Complex.neg_re, Complex.conj_re] at hβ ⊢
    rw [← hβ]
    push_cast
    ring

end Submission.Obl.transit_repelling_asymptotics
