import Submission.SevenRootReality

namespace Submission.FiveRootReality

open NumberField
open scoped ZMod

lemma phase_triple_cases
    (r₁ r₂ r₃ : ZMod 5) :
    (r₁ = 0 ∧ (r₂ = r₃ ∨ r₂ = -r₃)) ∨
    (r₂ = 0 ∧ (r₁ = r₃ ∨ r₁ = -r₃)) ∨
    (r₃ = 0 ∧ (r₁ = r₂ ∨ r₁ = -r₂)) ∨
    ((r₂ = r₁ ∨ r₂ = -r₁) ∧ (r₃ = r₁ ∨ r₃ = -r₁)) ∨
    SevenRootReality.SignedSingleton r₁ r₂ r₃ ∨
    SevenRootReality.SignedSingleton r₂ r₁ r₃ ∨
    SevenRootReality.SignedSingleton r₃ r₁ r₂ := by
  decide +revert

lemma missing_or_full_phase_cases
    (r₁ r₂ r₃ : ZMod 5) :
    (∃ q : ZMod 5,
      q ≠ r₁ ∧ q ≠ r₂ ∧ q ≠ r₃ ∧
      q ≠ -r₁ ∧ q ≠ -r₂ ∧ q ≠ -r₃) ∨
    (r₁ = 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧ r₂ ≠ r₃ ∧ r₂ ≠ -r₃) ∨
    (r₂ = 0 ∧ r₁ ≠ 0 ∧ r₃ ≠ 0 ∧ r₁ ≠ r₃ ∧ r₁ ≠ -r₃) ∨
    (r₃ = 0 ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₁ ≠ r₂ ∧ r₁ ≠ -r₂) := by
  decide +revert

lemma distinct_nonopposite_ratio
    (r s : ZMod 5) (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : r ≠ s) (hrns : r ≠ -s) :
    s = 2 * r ∨ s = 3 * r := by
  decide +revert

lemma primitive_five_pair_two {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 5) :
    let P := 1 + (y + y ^ 2) + (y + y ^ 2) ^ 2
    P ^ 2 + P - 1 = 0 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  dsimp
  ring_nf
  rw [show y ^ 8 = y ^ 3 by
    calc
      y ^ 8 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]]
  rw [show y ^ 7 = y ^ 2 by
    calc
      y ^ 7 = y ^ 5 * y ^ 2 := by ring
      _ = y ^ 2 := by rw [hy5, one_mul]]
  rw [show y ^ 6 = y by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]]
  have hy6 : y ^ 6 = y := by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]
  linear_combination
    (y ^ 2 + 3 * y + 1) * hsum +
      6 * hsum + 6 * hy5 - hy6

lemma primitive_five_pair_three {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 5) :
    let P := 1 + (y + y ^ 3) + (y + y ^ 3) ^ 2
    P ^ 2 + P - 1 = 0 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  dsimp
  ring_nf
  repeat' first
    | rw [show y ^ 12 = y ^ 2 by
        calc
          y ^ 12 = (y ^ 5) ^ 2 * y ^ 2 := by ring
          _ = y ^ 2 := by rw [hy5, one_pow, one_mul]]
    | rw [show y ^ 10 = 1 by
        calc
          y ^ 10 = (y ^ 5) ^ 2 := by ring
          _ = 1 := by rw [hy5, one_pow]]
    | rw [show y ^ 9 = y ^ 4 by
        calc
          y ^ 9 = y ^ 5 * y ^ 4 := by ring
          _ = y ^ 4 := by rw [hy5, one_mul]]
    | rw [show y ^ 8 = y ^ 3 by
        calc
          y ^ 8 = y ^ 5 * y ^ 3 := by ring
          _ = y ^ 3 := by rw [hy5, one_mul]]
    | rw [show y ^ 7 = y ^ 2 by
        calc
          y ^ 7 = y ^ 5 * y ^ 2 := by ring
          _ = y ^ 2 := by rw [hy5, one_mul]]
    | rw [show y ^ 6 = y by
        calc
          y ^ 6 = y ^ 5 * y := by ring
          _ = y := by rw [hy5, one_mul]]
  have hy6 : y ^ 6 = y := by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]
  have hy7 : y ^ 7 = y ^ 2 := by
    calc
      y ^ 7 = y ^ 5 * y ^ 2 := by ring
      _ = y ^ 2 := by rw [hy5, one_mul]
  have hy8 : y ^ 8 = y ^ 3 := by
    calc
      y ^ 8 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]
  linear_combination
    (y ^ 4 + 2 * y ^ 3 + 2 * y ^ 2 + y + 1) * hsum +
      4 * hsum - 5 * hy6 - 3 * hy7 - hy8

lemma primitive_five_pair_two_complement_sum
    {L : Type*} [Field L] {y : L} (hy : IsPrimitiveRoot y 5) :
    (1 + (y + y ^ 2) + (y + y ^ 2) ^ 2) +
      (1 + (y ^ 2 + y ^ 4) + (y ^ 2 + y ^ 4) ^ 2) = -1 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  ring_nf
  rw [show y ^ 8 = y ^ 3 by
    calc
      y ^ 8 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]]
  rw [show y ^ 6 = y by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]]
  linear_combination 3 * hsum

lemma primitive_five_pair_three_complement_sum
    {L : Type*} [Field L] {y : L} (hy : IsPrimitiveRoot y 5) :
    (1 + (y + y ^ 3) + (y + y ^ 3) ^ 2) +
      (1 + (y ^ 2 + y) + (y ^ 2 + y) ^ 2) = -1 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  ring_nf
  rw [show y ^ 6 = y by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]]
  linear_combination 3 * hsum

lemma real_pair_bounds_contradiction
    (A B T P : ℝ)
    (hsum : A + B = T) (hprod : A * B = P)
    (hTsq : T ^ 2 = 3) (hP : P ≤ -(3 : ℝ) / 2)
    (hA : |A| < (76 : ℝ) / 33)
    (hB : |B| < (76 : ℝ) / 33) : False := by
  have hH : (0 : ℝ) < 76 / 33 := by norm_num
  have hAsq : A ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have hprodA :
        0 < ((76 : ℝ) / 33 - |A|) * ((76 : ℝ) / 33 + |A|) :=
      mul_pos (sub_pos.mpr hA) (add_pos_of_pos_of_nonneg hH (abs_nonneg A))
    nlinarith [sq_abs A]
  have hBsq : B ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have hprodB :
        0 < ((76 : ℝ) / 33 - |B|) * ((76 : ℝ) / 33 + |B|) :=
      mul_pos (sub_pos.mpr hB) (add_pos_of_pos_of_nonneg hH (abs_nonneg B))
    nlinarith [sq_abs B]
  have hsumsq : A ^ 2 + B ^ 2 = 3 - 2 * P := by
    calc
      A ^ 2 + B ^ 2 = (A + B) ^ 2 - 2 * (A * B) := by ring
      _ = 3 - 2 * P := by rw [hsum, hprod, hTsq]
  have hdiffsq :
      (A ^ 2 - B ^ 2) ^ 2 = 3 * (3 - 4 * P) := by
    calc
      (A ^ 2 - B ^ 2) ^ 2 =
          (A + B) ^ 2 * ((A + B) ^ 2 - 4 * (A * B)) := by ring
      _ = 3 * (3 - 4 * P) := by rw [hsum, hprod, hTsq]
  have hlower : 27 ≤ (A ^ 2 - B ^ 2) ^ 2 := by
    nlinarith
  rcases le_total (A ^ 2) (B ^ 2) with hAB | hBA
  · have hdiff :
        B ^ 2 - A ^ 2 < 2 * ((76 : ℝ) / 33) ^ 2 - 6 := by
      nlinarith
    have hnonneg : 0 ≤ B ^ 2 - A ^ 2 := sub_nonneg.mpr hAB
    have hupper :
        (B ^ 2 - A ^ 2) ^ 2 <
          (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 := by
      nlinarith
    have hrat :
        (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 < 27 := by
      norm_num
    nlinarith [show (B ^ 2 - A ^ 2) ^ 2 =
      (A ^ 2 - B ^ 2) ^ 2 by ring]
  · have hdiff :
        A ^ 2 - B ^ 2 < 2 * ((76 : ℝ) / 33) ^ 2 - 6 := by
      nlinarith
    have hnonneg : 0 ≤ A ^ 2 - B ^ 2 := sub_nonneg.mpr hBA
    have hupper :
        (A ^ 2 - B ^ 2) ^ 2 <
          (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 := by
      nlinarith
    have hrat :
        (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 < 27 := by
      norm_num
    nlinarith

lemma four_real_images_contradiction
    {K : Type*} [Field K] (ι : K →+* ℂ)
    (A₁ B₁ A₂ B₂ : K)
    (hrealA₁ : (ι A₁).im = 0) (hrealB₁ : (ι B₁).im = 0)
    (hrealA₂ : (ι A₂).im = 0) (hrealB₂ : (ι B₂).im = 0)
    (hnormA₁ : ‖ι A₁‖ < (76 : ℝ) / 33)
    (hnormB₁ : ‖ι B₁‖ < (76 : ℝ) / 33)
    (hnormA₂ : ‖ι A₂‖ < (76 : ℝ) / 33)
    (hnormB₂ : ‖ι B₂‖ < (76 : ℝ) / 33)
    (hsum₁ : (A₁ + B₁) ^ 2 = 3)
    (hsum₂ : (A₂ + B₂) ^ 2 = 3)
    (hpoly₁ : (A₁ * B₁) ^ 2 + A₁ * B₁ - 1 = 0)
    (hprod_sum : A₁ * B₁ + A₂ * B₂ = -1) : False := by
  let a₁ : ℝ := (ι A₁).re
  let b₁ : ℝ := (ι B₁).re
  let a₂ : ℝ := (ι A₂).re
  let b₂ : ℝ := (ι B₂).re
  have hA₁ : ι A₁ = (a₁ : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [a₁, Complex.ofReal_im] using hrealA₁
  have hB₁ : ι B₁ = (b₁ : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [b₁, Complex.ofReal_im] using hrealB₁
  have hA₂ : ι A₂ = (a₂ : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [a₂, Complex.ofReal_im] using hrealA₂
  have hB₂ : ι B₂ = (b₂ : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [b₂, Complex.ofReal_im] using hrealB₂
  have habsA₁ : |a₁| < (76 : ℝ) / 33 := by
    rwa [hA₁, Complex.norm_real, Real.norm_eq_abs] at hnormA₁
  have habsB₁ : |b₁| < (76 : ℝ) / 33 := by
    rwa [hB₁, Complex.norm_real, Real.norm_eq_abs] at hnormB₁
  have habsA₂ : |a₂| < (76 : ℝ) / 33 := by
    rwa [hA₂, Complex.norm_real, Real.norm_eq_abs] at hnormA₂
  have habsB₂ : |b₂| < (76 : ℝ) / 33 := by
    rwa [hB₂, Complex.norm_real, Real.norm_eq_abs] at hnormB₂
  have hsum₁R : (a₁ + b₁) ^ 2 = 3 := by
    have h := congrArg ι hsum₁
    simp only [map_pow, map_add, map_ofNat, hA₁, hB₁] at h
    exact_mod_cast h
  have hsum₂R : (a₂ + b₂) ^ 2 = 3 := by
    have h := congrArg ι hsum₂
    simp only [map_pow, map_add, map_ofNat, hA₂, hB₂] at h
    exact_mod_cast h
  have hpoly₁R :
      (a₁ * b₁) ^ 2 + a₁ * b₁ - 1 = 0 := by
    have h := congrArg ι hpoly₁
    simp only [map_add, map_sub, map_pow, map_mul, map_one, map_zero,
      hA₁, hB₁] at h
    exact_mod_cast h
  have hprod_sumR : a₁ * b₁ + a₂ * b₂ = -1 := by
    have h := congrArg ι hprod_sum
    simp only [map_add, map_mul, map_neg, map_one, hA₁, hB₁, hA₂, hB₂] at h
    exact_mod_cast h
  have hlow : a₁ * b₁ ≤ -(3 : ℝ) / 2 ∨
      a₂ * b₂ ≤ -(3 : ℝ) / 2 := by
    by_contra h
    push Not at h
    have hp₁upper : a₁ * b₁ < (1 : ℝ) / 2 := by
      nlinarith [hprod_sumR, h.2]
    have hinter :
        0 < (a₁ * b₁ + (3 : ℝ) / 2) *
          ((1 : ℝ) / 2 - a₁ * b₁) :=
      mul_pos (by linarith [h.1]) (by linarith)
    nlinarith
  rcases hlow with hlow | hlow
  · exact real_pair_bounds_contradiction a₁ b₁ (a₁ + b₁)
      (a₁ * b₁) rfl rfl hsum₁R hlow habsA₁ habsB₁
  · exact real_pair_bounds_contradiction a₂ b₂ (a₂ + b₂)
      (a₂ * b₂) rfl rfl hsum₂R hlow habsA₂ habsB₂

lemma phase_pattern_contradiction
    {K : Type*} [Field K] (ι : K →+* ℂ)
    (A : ZMod 5 → K) (d k S₁ T₁ S₂ T₂ : K)
    (hk_sq : k ^ 2 = -1) (hdk : d * k = d ^ 2 - 1)
    (hk_rel : k = d - d⁻¹) (htrace_sq : (d + d⁻¹) ^ 2 = 3)
    (hST₁ : S₁ + T₁ = -1) (hST₂ : S₂ + T₂ = -1)
    (hA₁ : A 1 = d + k * S₁) (hB₁ : A (-1) = d + k * T₁)
    (hA₂ : A 2 = d + k * S₂) (hB₂ : A (-2) = d + k * T₂)
    (hpoly : (1 + S₁ + S₁ ^ 2) ^ 2 +
      (1 + S₁ + S₁ ^ 2) - 1 = 0)
    (hPsum :
      (1 + S₁ + S₁ ^ 2) + (1 + S₂ + S₂ ^ 2) = -1)
    (hAim : ∀ q : ZMod 5, q ≠ 0 → (ι (A q)).im = 0)
    (hAnorm : ∀ q : ZMod 5, q ≠ 0 →
      ‖ι (A q)‖ < (76 : ℝ) / 33) : False := by
  have hpair₁ : A 1 * A (-1) = 1 + S₁ + S₁ ^ 2 := by
    rw [hA₁, hB₁]
    calc
      (d + k * S₁) * (d + k * T₁) =
          d ^ 2 + d * k * (S₁ + T₁) + k ^ 2 * S₁ * T₁ := by ring
      _ = d ^ 2 - d * k - S₁ * T₁ := by rw [hST₁, hk_sq]; ring
      _ = 1 - S₁ * T₁ := by rw [hdk]; ring
      _ = 1 + S₁ + S₁ ^ 2 := by
        rw [show T₁ = -1 - S₁ by linear_combination hST₁]
        ring
  have hpair₂ : A 2 * A (-2) = 1 + S₂ + S₂ ^ 2 := by
    rw [hA₂, hB₂]
    calc
      (d + k * S₂) * (d + k * T₂) =
          d ^ 2 + d * k * (S₂ + T₂) + k ^ 2 * S₂ * T₂ := by ring
      _ = d ^ 2 - d * k - S₂ * T₂ := by rw [hST₂, hk_sq]; ring
      _ = 1 - S₂ * T₂ := by rw [hdk]; ring
      _ = 1 + S₂ + S₂ ^ 2 := by
        rw [show T₂ = -1 - S₂ by linear_combination hST₂]
        ring
  have hsum₁ : (A 1 + A (-1)) ^ 2 = 3 := by
    rw [hA₁, hB₁]
    rw [show d + k * S₁ + (d + k * T₁) =
      2 * d + k * (S₁ + T₁) by ring, hST₁]
    rw [show 2 * d + k * (-1) = d + d⁻¹ by rw [hk_rel]; ring]
    exact htrace_sq
  have hsum₂ : (A 2 + A (-2)) ^ 2 = 3 := by
    rw [hA₂, hB₂]
    rw [show d + k * S₂ + (d + k * T₂) =
      2 * d + k * (S₂ + T₂) by ring, hST₂]
    rw [show 2 * d + k * (-1) = d + d⁻¹ by rw [hk_rel]; ring]
    exact htrace_sq
  have hpoly₁ :
      (A 1 * A (-1)) ^ 2 + A 1 * A (-1) - 1 = 0 := by
    rw [hpair₁]
    exact hpoly
  have hprod_sum : A 1 * A (-1) + A 2 * A (-2) = -1 := by
    rw [hpair₁, hpair₂]
    exact hPsum
  exact four_real_images_contradiction ι
    (A 1) (A (-1)) (A 2) (A (-2))
    (hAim 1 (by decide)) (hAim (-1) (by decide))
    (hAim 2 (by decide)) (hAim (-2) (by decide))
    (hAnorm 1 (by decide)) (hAnorm (-1) (by decide))
    (hAnorm 2 (by decide)) (hAnorm (-2) (by decide))
    hsum₁ hsum₂ hpoly₁ hprod_sum

lemma phase_two_contradiction
    {K : Type*} [Field K] (ι : K →+* ℂ)
    (A : ZMod 5 → K) (d k y : K)
    (hk_sq : k ^ 2 = -1) (hdk : d * k = d ^ 2 - 1)
    (hk_rel : k = d - d⁻¹) (htrace_sq : (d + d⁻¹) ^ 2 = 3)
    (hy : IsPrimitiveRoot y 5)
    (hA₁ : A 1 = d + k * (y + y ^ 2))
    (hB₁ : A (-1) = d + k * (y ^ 4 + y ^ 3))
    (hA₂ : A 2 = d + k * (y ^ 2 + y ^ 4))
    (hB₂ : A (-2) = d + k * (y ^ 3 + y))
    (hAim : ∀ q : ZMod 5, q ≠ 0 → (ι (A q)).im = 0)
    (hAnorm : ∀ q : ZMod 5, q ≠ 0 →
      ‖ι (A q)‖ < (76 : ℝ) / 33) : False := by
  have hy_sum : y + y ^ 2 + y ^ 3 + y ^ 4 = -1 := by
    have h := hy.geom_sum_eq_zero (by norm_num : 1 < 5)
    simp only [Finset.sum_range_succ] at h
    linear_combination h
  apply phase_pattern_contradiction ι A d k
    (y + y ^ 2) (y ^ 4 + y ^ 3)
    (y ^ 2 + y ^ 4) (y ^ 3 + y)
    hk_sq hdk hk_rel htrace_sq
  · linear_combination hy_sum
  · linear_combination hy_sum
  · exact hA₁
  · exact hB₁
  · exact hA₂
  · exact hB₂
  · exact primitive_five_pair_two hy
  · exact primitive_five_pair_two_complement_sum hy
  · exact hAim
  · exact hAnorm

lemma phase_three_contradiction
    {K : Type*} [Field K] (ι : K →+* ℂ)
    (A : ZMod 5 → K) (d k y : K)
    (hk_sq : k ^ 2 = -1) (hdk : d * k = d ^ 2 - 1)
    (hk_rel : k = d - d⁻¹) (htrace_sq : (d + d⁻¹) ^ 2 = 3)
    (hy : IsPrimitiveRoot y 5)
    (hA₁ : A 1 = d + k * (y + y ^ 3))
    (hB₁ : A (-1) = d + k * (y ^ 4 + y ^ 2))
    (hA₂ : A 2 = d + k * (y ^ 2 + y))
    (hB₂ : A (-2) = d + k * (y ^ 3 + y ^ 4))
    (hAim : ∀ q : ZMod 5, q ≠ 0 → (ι (A q)).im = 0)
    (hAnorm : ∀ q : ZMod 5, q ≠ 0 →
      ‖ι (A q)‖ < (76 : ℝ) / 33) : False := by
  have hy_sum : y + y ^ 2 + y ^ 3 + y ^ 4 = -1 := by
    have h := hy.geom_sum_eq_zero (by norm_num : 1 < 5)
    simp only [Finset.sum_range_succ] at h
    linear_combination h
  apply phase_pattern_contradiction ι A d k
    (y + y ^ 3) (y ^ 4 + y ^ 2)
    (y ^ 2 + y) (y ^ 3 + y ^ 4)
    hk_sq hdk hk_rel htrace_sq
  · linear_combination hy_sum
  · linear_combination hy_sum
  · exact hA₁
  · exact hB₁
  · exact hA₂
  · exact hB₂
  · exact primitive_five_pair_three hy
  · exact primitive_five_pair_three_complement_sum hy
  · exact hAim
  · exact hAnorm

end Submission.FiveRootReality
