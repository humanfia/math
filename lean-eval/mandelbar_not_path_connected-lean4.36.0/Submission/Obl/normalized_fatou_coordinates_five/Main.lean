import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.normalized_fatou_coordinates_five.Abstract
import Submission.Obl.normalized_fatou_coordinates_five.Poly
import Submission.Obl.normalized_fatou_coordinates_five.LocalInverse

/-!
# Assembly: normalized Fatou coordinates for `f_c^5` at a simple parabolic point

With `g = f_c^5 = conj ∘ Q`, the coordinate `kap a z` at the parabolic point turns `g` into a
map `G₀ u = conj u + k + e / conj u + O(|u|⁻²)` near `∞` with `Re k = 1/2` (`G0_approx`).
The abstract theorem applied to `G₀` gives the attracting petal and coordinate; applied to
`u ↦ -H(-u)`, where `H` is the coordinate expression of the local inverse of `g`, it gives the
repelling coordinate, whose inverse is the repelling parametrization `Ψ`.
-/

open Polynomial Filter Topology Set Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.normalized_fatou_coordinates_five

/-- An injective critical orbit never meets a point fixed by `f_c^5`. -/
theorem iterate_c_ne {c z : ℂ} (h_inj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (h_fix : (Tantibar c)^[5] z = z) (m : ℕ) : (Tantibar c)^[m] c ≠ z := by
  intro h
  have h0 : Tantibar c 0 = c := by simp [Tantibar]
  have h1 : (Tantibar c)^[m + 1] 0 = z := by
    rw [Function.iterate_succ_apply, h0, h]
  have h2 : (Tantibar c)^[5 + (m + 1)] 0 = z := by
    rw [Function.iterate_add_apply, h1, h_fix]
  have := h_inj (h2.trans h1.symm)
  omega

/-- A map tending to `∞` still does after negation. -/
theorem tendsto_cocompact_neg {α : Type*} {l : Filter α} {f : α → ℂ}
    (h : Tendsto f l (cocompact ℂ)) : Tendsto (fun x => -f x) l (cocompact ℂ) :=
  tendsto_cocompact_of_norm (by simpa only [norm_neg] using tendsto_norm_of_cocompact h)

/-- The attracting half. -/
theorem attracting_part {c z a : ℂ} {Q : ℂ[X]} {R1 : ℝ} (ha0 : a ≠ 0) (hR1 : 1 ≤ R1)
    (hQ : ∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w))
    (h_inj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (h_fix : (Tantibar c)^[5] z = z)
    (h_tend : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {P : Set ℂ} {φ χ : ℂ → ℂ} {R₀ : ℝ}
    (hP : FatouConclusion (fun u => kap a z (conj (Q.eval (kapInv a z u)))) R1 P φ χ R₀) :
    ∃ (Φ : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ IsPreconnected U ∧ MapsTo ((Tantibar c)^[5]) U U ∧
      (∀ w ∈ U, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)) ∧
      DifferentiableOn ℂ Φ U ∧ InjOn Φ U ∧
      (∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2) ∧
      (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧
      (∀ᶠ n in atTop, (Tantibar c)^[10 * n] c ∈ U) := by
  obtain ⟨hPo, hPc, hPn, hPm, hPorb, hPseq, hφd, hφi, hφG, hχ, hχd, hχt⟩ := hP
  set G0 : ℂ → ℂ := fun u => kap a z (conj (Q.eval (kapInv a z u))) with hG0
  set f := Tantibar c with hf
  have hP0 : ∀ u ∈ P, u ≠ 0 := by
    intro u hu h
    have := hPn u hu
    rw [h, norm_zero] at this
    linarith
  have hconj : ∀ y : ℂ, y ≠ z → kap a z (f^[5] y) = G0 (kap a z y) := by
    intro y hy
    simp only [hG0, kapInv_kap ha0 hy, hQ]
  set U : Set ℂ := {w : ℂ | w ≠ z ∧ kap a z w ∈ P} with hU
  have hmaps : MapsTo (f^[5]) U U := by
    intro w hw
    have h1 : kap a z (f^[5] w) ∈ P := by rw [hconj w hw.1]; exact hPm hw.2
    refine ⟨fun h => ?_, h1⟩
    rw [h, kap_self] at h1
    exact hP0 0 h1 rfl
  have hstep : ∀ (n : ℕ) (x : ℂ), f^[10 * (n + 1)] x = f^[5] (f^[5] (f^[10 * n] x)) := by
    intro n x
    rw [show 10 * (n + 1) = 5 + (5 + 10 * n) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply]
  have hiter : ∀ n : ℕ, ∀ w ∈ U,
      f^[10 * n] w ∈ U ∧ kap a z (f^[10 * n] w) = (fun v => G0 (G0 v))^[n] (kap a z w) := by
    intro n
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := ih w hw
      have h3 := hmaps h1
      refine ⟨by rw [hstep]; exact hmaps h3, ?_⟩
      rw [hstep, hconj _ h3.1, hconj _ h1.1, h2, Function.iterate_succ_apply']
  refine ⟨fun w => φ (kap a z w), U, ?_, ?_, hmaps, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `U` is open
    have : U = {w : ℂ | w ≠ z} ∩ kap a z ⁻¹' P := rfl
    rw [this]
    exact (continuousOn_kap ha0).isOpen_inter_preimage isOpen_ne hPo
  · -- `U` is preconnected
    have : U = kapInv a z '' P := by
      ext w
      constructor
      · rintro ⟨hw, hwP⟩
        exact ⟨kap a z w, hwP, kapInv_kap ha0 hw⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨kapInv_ne ha0 (hP0 u hu), by rw [kap_kapInv ha0 (hP0 u hu)]; exact hu⟩
    rw [this]
    exact hPc.image _ (continuousOn_kapInv.mono fun u hu => hP0 u hu)
  · -- orbits in `U` converge to `z`
    intro w hw
    have h1 : Tendsto (fun n => kapInv a z ((fun v => G0 (G0 v))^[n] (kap a z w))) atTop (𝓝 z) :=
      (tendsto_kapInv ha0).comp (hPorb _ hw.2)
    refine h1.congr (fun n => ?_)
    obtain ⟨h2, h3⟩ := hiter n w hw
    rw [← h3, kapInv_kap ha0 h2.1]
  · -- holomorphy
    intro w hw
    have h1 : DifferentiableAt ℂ φ (kap a z w) := hφd.differentiableAt (hPo.mem_nhds hw.2)
    exact (h1.comp w (differentiableAt_kap ha0 hw.1)).differentiableWithinAt
  · -- injectivity
    intro w1 hw1 w2 hw2 heq
    exact kap_injOn ha0 hw1.1 hw2.1 (hφi hw1.2 hw2.2 heq)
  · -- the functional equation
    intro w hw
    show φ (kap a z (f^[5] w)) = conj (φ (kap a z w)) + 1 / 2
    rw [hconj w hw.1]
    exact hφG _ hw.2
  · -- a right half-plane is covered
    refine ⟨R₀, fun ξ hξ => ?_⟩
    obtain ⟨h1, h2⟩ := hχ ξ hξ
    refine ⟨kapInv a z (χ ξ), ⟨kapInv_ne ha0 (hP0 _ h1), ?_⟩, ?_⟩
    · rw [kap_kapInv ha0 (hP0 _ h1)]; exact h1
    · show φ (kap a z (kapInv a z (χ ξ))) = ξ
      rw [kap_kapInv ha0 (hP0 _ h1)]; exact h2
  · -- the critical orbit ends in `U`
    have hne : ∀ m : ℕ, f^[m] c ≠ z := iterate_c_ne h_inj h_fix
    have ht : Tendsto (fun n : ℕ => f^[10 * n] c) atTop (𝓝 z) := by
      have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
        tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
      refine (h_tend.comp h2).congr (fun n => ?_)
      simp only [Function.comp_apply]
      rw [show 5 * (2 * n) = 10 * n by ring]
    have ht' : Tendsto (fun n : ℕ => f^[10 * n] c) atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
        (Eventually.of_forall fun n => hne _)
    have hs : Tendsto (fun n : ℕ => kap a z (f^[10 * n] c)) atTop (cocompact ℂ) :=
      (tendsto_kap ha0).comp ht'
    have hrec : ∀ n : ℕ,
        kap a z (f^[10 * (n + 1)] c) = G0 (G0 (kap a z (f^[10 * n] c))) := by
      intro n
      have e2 : f^[5] (f^[10 * n] c) = f^[5 + 10 * n] c :=
        (Function.iterate_add_apply _ _ _ _).symm
      rw [hstep, hconj _ (by rw [e2]; exact hne _), hconj _ (hne _)]
    have := hPseq (fun n => kap a z (f^[10 * n] c)) (Eventually.of_forall hrec) hs
    exact this.mono fun n hn => ⟨hne _, hn⟩

/-- The repelling half. -/
theorem repelling_part {c z a : ℂ} {Q : ℂ[X]} {Qi : ℂ → ℂ} {R1' R2 : ℝ} (ha0 : a ≠ 0)
    (hR : R1' ≤ R2)
    (hQ : ∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w))
    (hloc : ∀ v : ℂ, R1' ≤ ‖v‖ → v ≠ 0 ∧
      Q.eval (Qi (conj (kapInv a z v))) = conj (kapInv a z v) ∧ Qi (conj (kapInv a z v)) ≠ z)
    {Pr : Set ℂ} {φr χr : ℂ → ℂ} {R₀r : ℝ}
    (hPr : FatouConclusion (fun u => -(kap a z (Qi (conj (kapInv a z (-u)))))) R2 Pr φr χr R₀r) :
    ∃ (Ψ : ℂ → ℂ) (R : ℝ), DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧
      InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
      (∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) ∧
      Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z) := by
  obtain ⟨hPo, hPc, hPn, hPm, hPorb, hPseq, hφd, hφi, hφG, hχ, hχd, hχt⟩ := hPr
  set Gr : ℂ → ℂ := fun u => -(kap a z (Qi (conj (kapInv a z (-u))))) with hGr
  have hfar : ∀ u ∈ Pr, R1' ≤ ‖-u‖ := by
    intro u hu
    rw [norm_neg]
    exact hR.trans (hPn u hu).le
  have hχ0 : ∀ ξ : ℂ, R₀r < ξ.re → -(χr ξ) ≠ 0 := fun ξ hξ =>
    (hloc _ (hfar _ (hχ ξ hξ).1)).1
  have hopen : IsOpen {ξ : ℂ | R₀r < ξ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hneg : ∀ ξ : ℂ, ξ.re < -R₀r → R₀r < (-ξ).re := by
    intro ξ hξ
    rw [Complex.neg_re]
    linarith
  refine ⟨fun ξ => kapInv a z (-(χr (-ξ))), R₀r, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨hv0, hQQ, hne⟩ := hloc (-v) (hfar v hvP)
    show (Tantibar c)^[5] (kapInv a z (-(χr (-ζ)))) = kapInv a z (-(χr (-(conj ζ + 1 / 2))))
    rw [← hv, ← heq]
    have : -(Gr v) = kap a z (Qi (conj (kapInv a z (-v)))) := by simp only [hGr, neg_neg]
    rw [this, kapInv_kap ha0 hne, hQ, hQQ, Complex.conj_conj]
  · -- `Ψ` tends to `z` at `∞`
    have h1 : Tendsto (fun ξ : ℂ => -ξ) (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R₀r})
        (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | R₀r < ξ.re}) := by
      refine Tendsto.inf ?_ ?_
      · exact tendsto_cocompact_neg tendsto_id
      · exact tendsto_principal_principal.2 (fun ξ hξ => hneg ξ hξ)
    have h2 : Tendsto (fun ξ : ℂ => -(χr (-ξ))) (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R₀r})
        (cocompact ℂ) :=
      tendsto_cocompact_neg (hχt.comp h1)
    exact (tendsto_kapInv ha0).comp h2

/-- The main theorem, with the hypotheses that are used. -/
theorem main_theorem (c z : ℂ)
    (h_inj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (h_tend : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    (∃ (Φ : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ IsPreconnected U ∧ MapsTo ((Tantibar c)^[5]) U U ∧
      (∀ w ∈ U, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)) ∧
      DifferentiableOn ℂ Φ U ∧ InjOn Φ U ∧
      (∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2) ∧
      (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧
      (∀ᶠ n in atTop, (Tantibar c)^[10 * n] c ∈ U)) ∧
    (∃ (Ψ : ℂ → ℂ) (R : ℝ), DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧
      InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
      (∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) ∧
      Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) := by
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
  have hG0d : ∀ u : ℂ, R1 < ‖u‖ →
      DifferentiableAt ℂ (fun v => conj (kap a z (conj (Q.eval (kapInv a z v))))) u := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu
      linarith
    exact G0_diff ha0 hu0 (hG0 u hu.le).1
  obtain ⟨P, φ, χ, R₀, hP⟩ :=
    fatou_abstract (G := fun u => kap a z (conj (Q.eval (kapInv a z u)))) hk hR1 hC
      (fun u hu => (hG0 u hu).2) hG0d
  refine ⟨attracting_part ha0 hR1 hQ h_inj h_fix h_tend hP, ?_⟩
  -- the repelling side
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
  exact repelling_part ha0 hR2' hQ
    (fun v hv => ⟨(hloc v hv).1, (hloc v hv).2.1, (hloc v hv).2.2.2.1⟩) hPr

end Submission.Obl.normalized_fatou_coordinates_five
