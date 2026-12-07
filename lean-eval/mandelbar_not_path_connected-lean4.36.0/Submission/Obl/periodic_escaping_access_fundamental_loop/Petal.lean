import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.normalized_fatou_coordinates_five.Main
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# The standard repelling petal at the parabolic point

We reassemble the repelling half of `normalized_fatou_coordinates_five.main_theorem`, keeping
the data that its statement forgets: the petal `W` (in the dynamical plane), the repelling
Fatou coordinate `φ` on it, the local inverse branch `L` of `f_c^10` fixing `z`, and the
absorption property: every backward orbit of `f_c^10` converging to `z` ends in `W`.
-/

open Polynomial Filter Topology Set Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.periodic_escaping_access_fundamental_loop

open Submission.Obl.normalized_fatou_coordinates_five

/-- A holomorphic local inverse of a polynomial at a point where its derivative is nonzero,
which is also a left inverse near that point. -/
theorem exists_local_inverse_left (Q : ℂ[X]) (z : ℂ) (hq1 : Q.derivative.eval z ≠ 0) :
    ∃ (Qi : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ Qi (Q.eval z) = z ∧
      (∀ v : ℂ, ‖v - Q.eval z‖ < ε → Q.eval (Qi v) = v ∧ DifferentiableAt ℂ Qi v) ∧
      Tendsto Qi (𝓝 (Q.eval z)) (𝓝 z) ∧ (∀ᶠ w in 𝓝 z, Qi (Q.eval w) = w) := by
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
  refine ⟨Qi, ε, hε, h0, fun v hv => hball (by rwa [dist_eq_norm]), ?_,
    hA.hasStrictDerivAt.eventually_left_inverse hd⟩
  have hc := hAi.continuousAt
  rw [ContinuousAt, h0] at hc
  exact hc

/-- The standard repelling petal at a simple parabolic point of `f_c^10`, with its repelling
Fatou coordinate `φ`, the local inverse branch `L` of `f_c^10` at `z`, and absorption of
backward orbits converging to `z`. -/
theorem exists_repelling_petal {c z : ℂ}
    (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ (W : Set ℂ) (φ L : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ IsOpen W ∧ (∀ w ∈ W, w ≠ z) ∧
      DifferentiableOn ℂ φ W ∧ InjOn φ W ∧
      (∀ w ∈ W, L w ∈ W ∧ (Tantibar c)^[10] (L w) = w ∧ φ (L w) = φ w - 1) ∧
      (∀ w : ℂ, ‖w - z‖ < ε → ‖(Tantibar c)^[5] w - z‖ < ε → L ((Tantibar c)^[10] w) = w) ∧
      (∀ s : ℕ → ℂ, Tendsto s atTop (𝓝 z) → (∀ n, s n ≠ z) →
        (∀ᶠ n in atTop, (Tantibar c)^[10] (s (n + 1)) = s n) → ∀ᶠ n in atTop, s n ∈ W) := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hz : Q.eval z = conj z := by
    have h := hQ z
    rw [h_fix] at h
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
  -- the repelling side
  have hq1ne : Q.derivative.eval z ≠ 0 := by
    intro h
    have h' : q1 = 0 := h
    rw [h', zero_mul] at hq1
    exact zero_ne_one hq1
  obtain ⟨Qi, ε, hε, hQiz, hQi, hQit, hQleft⟩ := exists_local_inverse_left Q z hq1ne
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
  -- the dynamical-plane data
  set f := Tantibar c with hf
  set gi : ℂ → ℂ := fun v => Qi (conj v) with hgi
  set L : ℂ → ℂ := fun w => gi (gi w) with hL
  set W : Set ℂ := {w | w ≠ z ∧ -(kap a z w) ∈ Pr} with hW
  set φ : ℂ → ℂ := fun w => -(φr (-(kap a z w))) with hφ
  -- `g ∘ gi = id` on the petal
  have hfar : ∀ w ∈ W, R1' ≤ ‖kap a z w‖ := by
    intro w hw
    have := hPn _ hw.2
    rw [norm_neg] at this
    linarith
  have hggi : ∀ w ∈ W, f^[5] (gi w) = w ∧ gi w ≠ z ∧ -(kap a z (gi w)) = Gr (-(kap a z w)) := by
    intro w hw
    obtain ⟨-, hQQ, -, hne, -⟩ := hloc (kap a z w) (hfar w hw)
    rw [kapInv_kap ha0 hw.1] at hQQ hne
    refine ⟨?_, hne, ?_⟩
    · rw [hQ]
      simp only [hgi]
      rw [hQQ, Complex.conj_conj]
    · simp only [hGr, hH, neg_neg, hgi]
      rw [kapInv_kap ha0 hw.1]
  have hgiW : ∀ w ∈ W, gi w ∈ W := by
    intro w hw
    obtain ⟨-, hne, heq⟩ := hggi w hw
    exact ⟨hne, by rw [heq]; exact hPm hw.2⟩
  -- left inverse property
  obtain ⟨ε₁, hε₁, hε₁b⟩ := Metric.eventually_nhds_iff.mp hQleft
  have hgig : ∀ x : ℂ, ‖x - z‖ < ε₁ → gi (f^[5] x) = x := by
    intro x hx
    simp only [hgi]
    rw [hQ, Complex.conj_conj]
    exact hε₁b (by rwa [dist_eq_norm])
  have hLF : ∀ w : ℂ, ‖w - z‖ < ε₁ → ‖f^[5] w - z‖ < ε₁ → L (f^[10] w) = w := by
    intro w hw hgw
    have h10 : f^[10] w = f^[5] (f^[5] w) := by
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
    simp only [hL]
    rw [h10, hgig _ hgw, hgig _ hw]
  refine ⟨W, φ, L, ε₁, hε₁, ?_, fun w hw => hw.1, ?_, ?_, ?_, hLF, ?_⟩
  · -- `W` is open
    have : W = {w : ℂ | w ≠ z} ∩ (fun w => -(kap a z w)) ⁻¹' Pr := rfl
    rw [this]
    exact ((continuousOn_kap ha0).neg).isOpen_inter_preimage isOpen_ne hPo
  · -- holomorphy
    intro w hw
    have h1 : DifferentiableAt ℂ φr (-(kap a z w)) := hφd.differentiableAt (hPo.mem_nhds hw.2)
    exact ((h1.comp w (differentiableAt_kap ha0 hw.1).neg).neg).differentiableWithinAt
  · -- injectivity
    intro w1 hw1 w2 hw2 heq
    have h1 : φr (-(kap a z w1)) = φr (-(kap a z w2)) := neg_inj.1 heq
    exact kap_injOn ha0 hw1.1 hw2.1 (neg_inj.1 (hφi hw1.2 hw2.2 h1))
  · -- the inverse branch
    intro w hw
    have hw' := hgiW w hw
    obtain ⟨h1, -, h3⟩ := hggi w hw
    obtain ⟨h1', -, h3'⟩ := hggi (gi w) hw'
    refine ⟨hgiW _ hw', ?_, ?_⟩
    · show f^[10] (gi (gi w)) = w
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, h1', h1]
    · show -(φr (-(kap a z (gi (gi w))))) = -(φr (-(kap a z w))) - 1
      rw [h3', h3, hφG _ (hPm hw.2), hφG _ hw.2]
      simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
      ring
  · -- absorption of backward orbits
    intro s hs hsz hrec
    set u : ℕ → ℂ := fun n => -(kap a z (s n)) with hu
    have hs' : Tendsto s atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs
        (Eventually.of_forall hsz)
    have hut : Tendsto u atTop (cocompact ℂ) :=
      tendsto_cocompact_neg ((tendsto_kap ha0).comp hs')
    have hg5 : Tendsto (fun n => f^[5] (s n)) atTop (𝓝 z) := by
      have hc : Continuous (f^[5]) := by
        have : Continuous f := by
          simp only [hf]
          unfold Tantibar
          fun_prop
        exact this.iterate 5
      have := (hc.tendsto z).comp hs
      rwa [h_fix] at this
    have hnear1 : ∀ᶠ n in atTop, ‖s (n + 1) - z‖ < ε₁ := by
      have := (tendsto_add_atTop_iff_nat 1).2 hs
      exact (Metric.tendsto_nhds.1 this ε₁ hε₁).mono fun n hn => by rwa [← dist_eq_norm]
    have hnear2 : ∀ᶠ n in atTop, ‖f^[5] (s (n + 1)) - z‖ < ε₁ := by
      have := (tendsto_add_atTop_iff_nat 1).2 hg5
      exact (Metric.tendsto_nhds.1 this ε₁ hε₁).mono fun n hn => by rwa [← dist_eq_norm]
    have hrec' : ∀ᶠ n in atTop, u (n + 1) = Gr (Gr (u n)) := by
      filter_upwards [hrec, hnear1, hnear2] with n hn h1 h2
      have hL1 : L (s n) = s (n + 1) := by rw [← hn]; exact hLF _ h1 h2
      have h10 : f^[10] (s (n + 1)) = f^[5] (f^[5] (s (n + 1))) := by
        rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
      have hgi1 : gi (s n) = f^[5] (s (n + 1)) := by rw [← hn, h10, hgig _ h2]
      have hgine : gi (s n) ≠ z := by
        rw [hgi1]
        intro h0
        apply hsz n
        rw [← hn, h10, h0, h_fix]
      simp only [hu, hGr, hH, neg_neg]
      rw [kapInv_kap ha0 (hsz n), kapInv_kap ha0 hgine]
      show -(kap a z (s (n + 1))) = -(kap a z (L (s n)))
      rw [hL1]
    filter_upwards [hPseq u hrec' hut] with n hn
    exact ⟨hsz n, hn⟩

end Submission.Obl.periodic_escaping_access_fundamental_loop
