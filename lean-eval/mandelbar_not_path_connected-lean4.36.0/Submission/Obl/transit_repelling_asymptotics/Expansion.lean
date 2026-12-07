import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Main

/-!
# The coefficient of `1/u` of the parabolic map

For the polynomial `F = f_c^10` with `F z = z`, `F' z = 1`, `F'' z = 2 a ≠ 0`,
`kap a z ∘ F ∘ kapInv a z = u + 1 + β / u + O(|u|⁻²)` with `β = 1 - F'''(z) / (6 a²)`
(`kap_poly_approx`). Comparing with the expansion of `G₀ ∘ G₀` given by o012's `F_approx`
(for the antiholomorphic `G₀ = kap ∘ f_c^5 ∘ kapInv`) identifies `bcoef e` with `β`
(`bcoef_eq_beta`).
-/

open Polynomial Filter Topology Set Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_repelling_asymptotics

open Submission.Obl.normalized_fatou_coordinates_five

/-- The third Taylor coefficient is a sixth of the third derivative. -/
theorem taylor_coeff_three (Q : ℂ[X]) (z : ℂ) :
    (taylor z Q).coeff 3 = Q.derivative.derivative.derivative.eval z / 6 := by
  have h := congrArg (fun f => f Q) (factorial_smul_hasseDeriv (R := ℂ) (k := 3))
  simp only [LinearMap.smul_apply, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id] at h
  rw [taylor_coeff, ← h, eval_smul, nsmul_eq_mul]
  norm_num [Nat.factorial]

/-- The reciprocal of `1 - s + c s² + δ` with `δ = O(s³)`. -/
theorem recip_bound {s c δ : ℂ} {L : ℝ} (hL : 0 ≤ L) (hs : ‖s‖ ≤ 1)
    (hsmall : (1 + ‖c‖ + L) * ‖s‖ ≤ 1 / 2) (hδ : ‖δ‖ ≤ L * ‖s‖ ^ 3) :
    1 - s + c * s ^ 2 + δ ≠ 0 ∧
    ‖1 / (1 - s + c * s ^ 2 + δ) - (1 + s + (1 - c) * s ^ 2)‖ ≤
      2 * (‖2 * c - 1‖ + ‖c * (1 - c)‖ + 3 * L) * ‖s‖ ^ 3 := by
  set D := 1 - s + c * s ^ 2 + δ with hD
  set T := 1 + s + (1 - c) * s ^ 2 with hT
  have hs0 := norm_nonneg s
  have hc0 := norm_nonneg c
  have hs2 : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith
  have hs3 : ‖s‖ ^ 3 ≤ ‖s‖ := by nlinarith
  have hs4 : ‖s‖ ^ 4 ≤ ‖s‖ ^ 3 := by
    have : ‖s‖ ^ 4 = ‖s‖ * ‖s‖ ^ 3 := by ring
    rw [this]
    have : 0 ≤ ‖s‖ ^ 3 := by positivity
    nlinarith
  have hD1 : ‖D - 1‖ ≤ 1 / 2 := by
    have e1 : D - 1 = -s + c * s ^ 2 + δ := by rw [hD]; ring
    rw [e1]
    calc ‖-s + c * s ^ 2 + δ‖ ≤ ‖-s‖ + ‖c * s ^ 2‖ + ‖δ‖ := norm_add₃_le
      _ = ‖s‖ + ‖c‖ * ‖s‖ ^ 2 + ‖δ‖ := by rw [norm_neg, norm_mul, norm_pow]
      _ ≤ ‖s‖ + ‖c‖ * ‖s‖ + L * ‖s‖ := by
          have h1 : ‖c‖ * ‖s‖ ^ 2 ≤ ‖c‖ * ‖s‖ := mul_le_mul_of_nonneg_left hs2 hc0
          have h2 : L * ‖s‖ ^ 3 ≤ L * ‖s‖ := mul_le_mul_of_nonneg_left hs3 hL
          linarith
      _ = (1 + ‖c‖ + L) * ‖s‖ := by ring
      _ ≤ 1 / 2 := hsmall
  have hDn : 1 / 2 ≤ ‖D‖ := by
    have := norm_sub_norm_le (1 : ℂ) D
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, norm_zero] at hDn
    linarith
  have hTn : ‖T‖ ≤ 3 := by
    calc ‖T‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ + ‖(1 - c) * s ^ 2‖ := norm_add₃_le
      _ = 1 + ‖s‖ + ‖1 - c‖ * ‖s‖ ^ 2 := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ 1 + 1 + (1 + ‖c‖) * ‖s‖ := by
          have h1 : ‖1 - c‖ ≤ 1 + ‖c‖ := by
            have := norm_sub_le (1 : ℂ) c
            rwa [norm_one] at this
          have h2 : ‖1 - c‖ * ‖s‖ ^ 2 ≤ (1 + ‖c‖) * ‖s‖ :=
            mul_le_mul h1 hs2 (by positivity) (by positivity)
          linarith
      _ ≤ 3 := by nlinarith
  have hid : T * D - 1 = (2 * c - 1) * s ^ 3 + c * (1 - c) * s ^ 4 + δ * T := by
    rw [hT, hD]
    ring
  have hE : ‖T * D - 1‖ ≤ (‖2 * c - 1‖ + ‖c * (1 - c)‖ + 3 * L) * ‖s‖ ^ 3 := by
    rw [hid]
    calc ‖(2 * c - 1) * s ^ 3 + c * (1 - c) * s ^ 4 + δ * T‖
        ≤ ‖(2 * c - 1) * s ^ 3‖ + ‖c * (1 - c) * s ^ 4‖ + ‖δ * T‖ := norm_add₃_le
      _ = ‖2 * c - 1‖ * ‖s‖ ^ 3 + ‖c * (1 - c)‖ * ‖s‖ ^ 4 + ‖δ‖ * ‖T‖ := by
          rw [norm_mul (2 * c - 1), norm_mul (c * (1 - c)), norm_mul δ, norm_pow, norm_pow]
      _ ≤ ‖2 * c - 1‖ * ‖s‖ ^ 3 + ‖c * (1 - c)‖ * ‖s‖ ^ 3 + L * ‖s‖ ^ 3 * 3 := by
          have h1 : ‖c * (1 - c)‖ * ‖s‖ ^ 4 ≤ ‖c * (1 - c)‖ * ‖s‖ ^ 3 :=
            mul_le_mul_of_nonneg_left hs4 (norm_nonneg _)
          have h2 : ‖δ‖ * ‖T‖ ≤ L * ‖s‖ ^ 3 * 3 :=
            mul_le_mul hδ hTn (norm_nonneg _) (by positivity)
          linarith
      _ = (‖2 * c - 1‖ + ‖c * (1 - c)‖ + 3 * L) * ‖s‖ ^ 3 := by ring
  refine ⟨hD0, ?_⟩
  have h2 : 1 / D - T = -(T * D - 1) / D := by
    field_simp
    ring
  rw [h2, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ (‖2 * c - 1‖ + ‖c * (1 - c)‖ + 3 * L) * ‖s‖ ^ 3 := by positivity
  nlinarith

/-- The expansion of a polynomial with `P z = z`, `P' z = 1`, `P'' z = 2 a` in the coordinate
`kap a z` at `∞`. -/
theorem kap_poly_approx {P : ℂ[X]} {z a : ℂ} (ha0 : a ≠ 0) (hP0 : P.eval z = z)
    (hP1 : P.derivative.eval z = 1) (hP2 : P.derivative.derivative.eval z / 2 = a) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ y : ℂ, R ≤ ‖y‖ →
      P.eval (kapInv a z y) ≠ z ∧
      ‖kap a z (P.eval (kapInv a z y)) -
          (y + 1 + (1 - (taylor z P).coeff 3 / a ^ 2) / y)‖ ≤ C / ‖y‖ ^ 2 := by
  obtain ⟨K, hK, hT⟩ := taylor_bound P z
  rw [hP0, hP1, hP2] at hT
  set B3 := (taylor z P).coeff 3 with hB3
  set c := B3 / a ^ 2 with hc
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set L := K / ‖a‖ ^ 3 with hLdef
  have hL : 0 ≤ L := by positivity
  refine ⟨max 1 (max (1 / ‖a‖) (2 * (1 + ‖c‖ + L))),
    2 * (‖2 * c - 1‖ + ‖c * (1 - c)‖ + 3 * L), le_max_left _ _, by positivity, ?_⟩
  intro y hy
  have hy1 : 1 ≤ ‖y‖ := le_trans (le_max_left _ _) hy
  have hy2 : 1 / ‖a‖ ≤ ‖y‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy3 : 2 * (1 + ‖c‖ + L) ≤ ‖y‖ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hyn : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp hyn
  set s : ℂ := 1 / y with hs
  set h : ℂ := -1 / (a * y) with hh
  have hkI : kapInv a z y = z + h := by
    rw [kapInv, hh]
    ring
  have hhn : ‖h‖ = 1 / (‖a‖ * ‖y‖) := by
    rw [hh, norm_div, norm_neg, norm_one, norm_mul]
  have hh1 : ‖h‖ ≤ 1 := by
    rw [hhn, div_le_iff₀ (by positivity), one_mul]
    rw [div_le_iff₀ han] at hy2
    linarith
  set ε := P.eval (z + h) - (z + 1 * h + a * h ^ 2 + B3 * h ^ 3) with hεdef
  have hε : ‖ε‖ ≤ K * ‖h‖ ^ 4 := hT h hh1
  set δ := -a * ε * y with hδdef
  have hsn : ‖s‖ = 1 / ‖y‖ := by rw [hs, norm_div, norm_one]
  have hδ : ‖δ‖ ≤ L * ‖s‖ ^ 3 := by
    rw [hδdef, norm_mul, norm_mul, norm_neg, hsn, hLdef]
    calc ‖a‖ * ‖ε‖ * ‖y‖ ≤ ‖a‖ * (K * ‖h‖ ^ 4) * ‖y‖ := by gcongr
      _ = K / ‖a‖ ^ 3 * (1 / ‖y‖) ^ 3 := by
          rw [hhn]
          field_simp
  have hs1 : ‖s‖ ≤ 1 := by
    rw [hsn, div_le_one hyn]
    exact hy1
  have hsmall : (1 + ‖c‖ + L) * ‖s‖ ≤ 1 / 2 := by
    rw [hsn, ← mul_div_assoc, mul_one, div_le_iff₀ hyn]
    linarith
  obtain ⟨hD0, hbound⟩ := recip_bound hL hs1 hsmall hδ
  have hPe : P.eval (z + h) = z + 1 * h + a * h ^ 2 + B3 * h ^ 3 + ε := by
    rw [hεdef]
    ring
  have hdiff : a * (P.eval (kapInv a z y) - z) = -s * (1 - s + c * s ^ 2 + δ) := by
    rw [hkI, hPe, hδdef, hc, hs, hh]
    field_simp
    ring
  have hs0 : s ≠ 0 := by
    rw [hs]
    exact one_div_ne_zero hy0
  have hne : P.eval (kapInv a z y) ≠ z := by
    intro heq
    have h1 : a * (P.eval (kapInv a z y) - z) = 0 := by rw [heq, sub_self, mul_zero]
    rw [hdiff] at h1
    exact mul_ne_zero (neg_ne_zero.mpr hs0) hD0 h1
  refine ⟨hne, ?_⟩
  have hkap : kap a z (P.eval (kapInv a z y)) = y * (1 / (1 - s + c * s ^ 2 + δ)) := by
    rw [kap, hdiff]
    rw [hs] at hD0 ⊢
    field_simp
  have hid : kap a z (P.eval (kapInv a z y)) - (y + 1 + (1 - c) / y) =
      y * (1 / (1 - s + c * s ^ 2 + δ) - (1 + s + (1 - c) * s ^ 2)) := by
    rw [hkap, hs]
    field_simp
  rw [hid, norm_mul]
  calc ‖y‖ * ‖1 / (1 - s + c * s ^ 2 + δ) - (1 + s + (1 - c) * s ^ 2)‖
      ≤ ‖y‖ * (2 * (‖2 * c - 1‖ + ‖c * (1 - c)‖ + 3 * L) * ‖s‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = 2 * (‖2 * c - 1‖ + ‖c * (1 - c)‖ + 3 * L) / ‖y‖ ^ 2 := by
        rw [hsn]
        field_simp

/-- Two expansions of the same map force equal coefficients of `1/u`. -/
theorem coeff_eq_of_approx {f : ℂ → ℂ} {b₁ b₂ w : ℂ} {R C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂)
    (h1 : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u - (u + 1 + b₁ / u)‖ ≤ C₁ / ‖u‖ ^ 2)
    (h2 : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u - (u + 1 + b₂ / (u + w))‖ ≤ C₂ / ‖u + w‖ ^ 2) :
    b₁ = b₂ := by
  have key : ∀ t : ℝ, max (max R 1) (2 * ‖w‖ + 1) ≤ t →
      ‖b₁ - b₂‖ ≤ (C₁ + 4 * C₂ + 2 * ‖b₂‖ * ‖w‖) / t := by
    intro t ht
    have htR : R ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht1 : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have htw : 2 * ‖w‖ + 1 ≤ t := le_trans (le_max_right _ _) ht
    have htpos : 0 < t := by linarith
    have hnt : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
    have htw' : t / 2 ≤ ‖(t : ℂ) + w‖ := by
      have := norm_sub_norm_le (t : ℂ) (-w)
      rw [norm_neg, sub_neg_eq_add, hnt] at this
      linarith
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    have htw0 : (t : ℂ) + w ≠ 0 := by
      intro h
      rw [h, norm_zero] at htw'
      linarith
    have e1 := h1 t (by rw [hnt]; exact htR)
    have e2 := h2 t (by rw [hnt]; exact htR)
    rw [hnt] at e1
    have hid : b₁ - b₂ = (t : ℂ) * ((f t - (t + 1 + b₂ / (t + w))) - (f t - (t + 1 + b₁ / t))) -
        b₂ * w / (t + w) := by
      field_simp
      ring
    rw [hid]
    have e3 : ‖b₂ * w / ((t : ℂ) + w)‖ ≤ ‖b₂‖ * ‖w‖ / (t / 2) := by
      rw [norm_div, norm_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) htw'
    have e4 : C₂ / ‖(t : ℂ) + w‖ ^ 2 ≤ C₂ / (t / 2) ^ 2 := by
      apply div_le_div_of_nonneg_left hC₂ (by positivity)
      exact pow_le_pow_left₀ (by positivity) htw' 2
    calc ‖(t : ℂ) * ((f t - (t + 1 + b₂ / (t + w))) - (f t - (t + 1 + b₁ / t))) -
          b₂ * w / (t + w)‖
        ≤ ‖(t : ℂ) * ((f t - (t + 1 + b₂ / (t + w))) - (f t - (t + 1 + b₁ / t)))‖ +
          ‖b₂ * w / (t + w)‖ := norm_sub_le _ _
      _ ≤ t * (‖f t - (t + 1 + b₂ / (t + w))‖ + ‖f t - (t + 1 + b₁ / t)‖) +
          ‖b₂‖ * ‖w‖ / (t / 2) := by
          rw [norm_mul, hnt]
          gcongr
          exact norm_sub_le _ _
      _ ≤ t * (C₂ / (t / 2) ^ 2 + C₁ / t ^ 2) + ‖b₂‖ * ‖w‖ / (t / 2) := by
          gcongr
          exact e2.trans e4
      _ = (C₁ + 4 * C₂ + 2 * ‖b₂‖ * ‖w‖) / t := by
          field_simp
          ring
  have hlim : Tendsto (fun t : ℝ => (C₁ + 4 * C₂ + 2 * ‖b₂‖ * ‖w‖) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hle : ‖b₁ - b₂‖ ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨_, key⟩)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- The coefficient `bcoef e` of the normalized antiholomorphic map is the `β` of `F = f^10`. -/
theorem bcoef_eq_beta {c z a k e : ℂ} {R1 C : ℝ} {G0 : ℂ → ℂ}
    (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (ha : a = deriv (deriv ((Tantibar c)^[10])) z / 2) (ha0 : a ≠ 0)
    (hG0 : ∀ u, G0 u = kap a z ((Tantibar c)^[5] (kapInv a z u)))
    (hk : k.re = 1 / 2) (hR1 : 1 ≤ R1) (hC : 0 ≤ C)
    (hne : ∀ u : ℂ, R1 ≤ ‖u‖ → (Tantibar c)^[5] (kapInv a z u) ≠ z)
    (hG : ∀ u : ℂ, R1 ≤ ‖u‖ → ‖G0 u - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2)
    (hGd : ∀ u : ℂ, R1 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (G0 v)) u) :
    (bcoef e : ℂ) = 1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * a ^ 2) := by
  obtain ⟨R1', C', hR1', hshift⟩ := fatouHyp_shift hk hR1 hC hG hGd
  obtain ⟨R3, C3, hR3, hC3, hFa⟩ := hshift.F_approx
  obtain ⟨Q, hQ⟩ := exists_Q c
  set P : ℂ[X] := (Q.map (starRingEnd ℂ)).comp Q with hPdef
  have hF : (Tantibar c)^[10] = fun w => P.eval w := iterate_ten_eq hQ
  have hF2 : ∀ x, (Tantibar c)^[5] ((Tantibar c)^[5] x) = P.eval x := by
    intro x
    rw [← Function.iterate_add_apply]
    exact congrFun hF x
  have hP0 : P.eval z = z := by rw [← hF2, h_fix, h_fix]
  have hd1F : deriv ((Tantibar c)^[10]) = fun w => P.derivative.eval w := by
    rw [hF]
    funext w
    exact Polynomial.deriv P
  have hd2F : deriv (deriv ((Tantibar c)^[10])) = fun w => P.derivative.derivative.eval w := by
    rw [hd1F]
    funext w
    exact Polynomial.deriv _
  have hd3F : deriv (deriv (deriv ((Tantibar c)^[10]))) =
      fun w => P.derivative.derivative.derivative.eval w := by
    rw [hd2F]
    funext w
    exact Polynomial.deriv _
  have hP1 : P.derivative.eval z = 1 := by rw [← h_d1, hd1F]
  have hP2 : P.derivative.derivative.eval z / 2 = a := by rw [ha, hd2F]
  have hB3 : (taylor z P).coeff 3 = deriv (deriv (deriv ((Tantibar c)^[10]))) z / 6 := by
    rw [taylor_coeff_three, hd3F]
  obtain ⟨R4, C4, hR4, hC4, hPa⟩ := kap_poly_approx ha0 hP0 hP1 hP2
  have hβ : 1 - (taylor z P).coeff 3 / a ^ 2 =
      1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * a ^ 2) := by
    rw [hB3]
    field_simp
  rw [← hβ]
  set w : ℂ := ((k.im / 2 : ℝ) : ℂ) * Complex.I with hw
  have hcomp : ∀ y : ℂ, R1 ≤ ‖y‖ → G0 (G0 y) = kap a z (P.eval (kapInv a z y)) := by
    intro y hy
    rw [hG0 (G0 y), hG0 y, kapInv_kap ha0 (hne y hy), hF2]
  apply coeff_eq_of_approx (f := fun u => G0 (G0 (u + w)) - w) (w := w)
    (R := max R3 (R1 + ‖w‖ + R4)) hC3 hC4
  · intro u hu
    have h1 := hFa u (le_trans (le_max_left _ _) hu)
    simp only [sub_add_cancel] at h1
    exact h1
  · intro u hu
    have hu' : R1 + ‖w‖ + R4 ≤ ‖u‖ := le_trans (le_max_right _ _) hu
    have hnw : ‖u‖ - ‖w‖ ≤ ‖u + w‖ := by
      have := norm_sub_norm_le u (-w)
      rwa [norm_neg, sub_neg_eq_add] at this
    have hR40 : 0 ≤ R4 := by linarith
    have hy : R1 ≤ ‖u + w‖ := by linarith
    have hy4 : R4 ≤ ‖u + w‖ := by linarith
    show ‖G0 (G0 (u + w)) - w - (u + 1 + _ / (u + w))‖ ≤ C4 / ‖u + w‖ ^ 2
    rw [hcomp _ hy]
    have h3 := (hPa (u + w) hy4).2
    have h4 : kap a z (P.eval (kapInv a z (u + w))) - w -
        (u + 1 + (1 - (taylor z P).coeff 3 / a ^ 2) / (u + w)) =
        kap a z (P.eval (kapInv a z (u + w))) -
        (u + w + 1 + (1 - (taylor z P).coeff 3 / a ^ 2) / (u + w)) := by ring
    rw [h4]
    exact h3

end Submission.Obl.transit_repelling_asymptotics
