import Submission.SmallFiveCross

namespace Submission.SmallFiveFourier

set_option maxHeartbeats 800000

lemma primitive_five_unit_star
    {y : ℂ} (hy : IsPrimitiveRoot y 5) :
    star y = y ^ 4 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hstar_inv :=
    TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
      (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
  have hy_inv : y⁻¹ = y ^ 4 := by
    apply mul_right_cancel₀ hy_ne
    rw [inv_mul_cancel₀ hy_ne]
    calc
      1 = y ^ 5 := hy5.symm
      _ = y ^ 4 * y := by ring
  simpa only [RingHom.id_apply, hy_inv] using hstar_inv

lemma primitive_five_two_pair_square_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1) (D : ℝ) (hD : D ^ 2 = 1) :
    let T : ℂ := z + star z
    let A₁ : ℂ := (y + y ^ 4) * D + y ^ 2 * z + y ^ 3 * star z
    let A₂ : ℂ := (y ^ 2 + y ^ 3) * D + y ^ 4 * z + y * star z
    let A₃ : ℂ := (y ^ 3 + y ^ 2) * D + y * z + y ^ 4 * star z
    let A₄ : ℂ := (y ^ 4 + y) * D + y ^ 3 * z + y ^ 2 * star z
    A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 =
      16 - 4 * D * T - T ^ 2 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hz_mul : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hz_mul' : z * (starRingEnd ℂ) z = 1 := by
    simpa only [Complex.star_def] using hz_mul
  have hDC : ((D : ℂ) ^ 2) = 1 := by exact_mod_cast hD
  dsimp only
  ring_nf
  simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
    pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5]
  norm_num
  rw [hDC, hz_mul']
  ring_nf
  linear_combination
    (2 + 4 * D * z + 4 * D * (starRingEnd ℂ) z +
      z ^ 2 + ((starRingEnd ℂ) z) ^ 2) * hysum

lemma primitive_five_two_pair_fourth_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1) (D : ℝ) (hD : D ^ 2 = 1) :
    let T : ℂ := z + star z
    let A₁ : ℂ := (y + y ^ 4) * D + y ^ 2 * z + y ^ 3 * star z
    let A₂ : ℂ := (y ^ 2 + y ^ 3) * D + y ^ 4 * z + y * star z
    let A₃ : ℂ := (y ^ 3 + y ^ 2) * D + y * z + y ^ 4 * star z
    let A₄ : ℂ := (y ^ 4 + y) * D + y ^ 3 * z + y ^ 2 * star z
    A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
      164 + 12 * D * T ^ 3 - 24 * T ^ 2 -
        72 * D * T - T ^ 4 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hz_mul : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hDC : ((D : ℂ) ^ 2) = 1 := by exact_mod_cast hD
  have hDC3 : ((D : ℂ) ^ 3) = (D : ℂ) := by
    calc
      (D : ℂ) ^ 3 = (D : ℂ) ^ 2 * (D : ℂ) := by ring
      _ = (D : ℂ) := by rw [hDC, one_mul]
  have hDC4 : ((D : ℂ) ^ 4) = 1 := by
    calc
      (D : ℂ) ^ 4 = ((D : ℂ) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hDC, one_pow]
  have hz_ne : z ≠ 0 := by
    intro hzero
    subst z
    norm_num at hz
  have hstar_z : star z = z⁻¹ := by
    apply mul_left_cancel₀ hz_ne
    rw [hz_mul, mul_inv_cancel₀ hz_ne]
  dsimp only
  rw [hstar_z]
  field_simp [hz_ne]
  ring_nf
  simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
    pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
    pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
    pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
    pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 14 hy5,
    pow_eq_pow_mod 15 hy5, pow_eq_pow_mod 16 hy5]
  norm_num
  rw [hDC, hDC3, hDC4]
  ring_nf
  linear_combination
    (1 + 4 * D * z + 28 * z ^ 2 + 52 * D * z ^ 3 +
      34 * z ^ 4 + 52 * D * z ^ 5 + 28 * z ^ 6 +
      4 * D * z ^ 7 + z ^ 8) * hysum

lemma centered_cubic_average_lower
    {I : Type*} [Fintype I] [Nonempty I]
    (T : I → ℝ) (hbound : ∀ i, -2 ≤ T i ∧ T i ≤ 2)
    (hmean : ∑ i, T i = 0) :
    -2 * Fintype.card I ≤ ∑ i, T i ^ 3 := by
  have hpoint (i : I) :
      0 ≤ (T i + 2) * (T i - 1) ^ 2 := by
    exact mul_nonneg (by linarith [(hbound i).1]) (sq_nonneg _)
  have hsum : 0 ≤ ∑ i, (T i + 2) * (T i - 1) ^ 2 :=
    Finset.sum_nonneg fun i _ => hpoint i
  have hexpand (i : I) :
      (T i + 2) * (T i - 1) ^ 2 = T i ^ 3 - 3 * T i + 2 := by
    ring
  simp_rw [hexpand] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  rw [hmean] at hsum
  nlinarith

lemma centered_cubic_average_upper
    {I : Type*} [Fintype I] [Nonempty I]
    (T : I → ℝ) (hbound : ∀ i, -2 ≤ T i ∧ T i ≤ 2)
    (hmean : ∑ i, T i = 0) :
    ∑ i, T i ^ 3 ≤ 2 * Fintype.card I := by
  have hpoint (i : I) :
      0 ≤ (2 - T i) * (T i + 1) ^ 2 := by
    exact mul_nonneg (by linarith [(hbound i).2]) (sq_nonneg _)
  have hsum : 0 ≤ ∑ i, (2 - T i) * (T i + 1) ^ 2 :=
    Finset.sum_nonneg fun i _ => hpoint i
  have hexpand (i : I) :
      (2 - T i) * (T i + 1) ^ 2 = -T i ^ 3 + 3 * T i + 2 := by
    ring
  simp_rw [hexpand] at hsum
  simp only [Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  rw [hmean] at hsum
  nlinarith

lemma fifth_fourier_average_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (D s : ℝ) (T A₁ A₂ A₃ A₄ : I → ℝ)
    (hD : D ^ 2 = 1)
    (hs : s = 1 ∨ s = 2 ∨ s = 3)
    (hTbound : ∀ i, -2 ≤ T i ∧ T i ≤ 2)
    (hTmean : ∑ i, T i = 0)
    (hTsq :
      ∑ i, T i ^ 2 = (4 - s) * Fintype.card I)
    (hs_one : s = 1 → ∀ i, T i ^ 2 = 3)
    (hphase_sq : ∀ i,
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        16 - 4 * D * T i - T i ^ 2)
    (hphase_four : ∀ i,
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        164 + 12 * D * T i ^ 3 - 24 * T i ^ 2 -
          72 * D * T i - T i ^ 4)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    False := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hDcases : D = 1 ∨ D = -1 := by
    have hfactor : (D - 1) * (D + 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfactor with hone | hneg
    · exact Or.inl (sub_eq_zero.mp hone)
    · exact Or.inr (by linarith)
  have hpoint (i : I) :
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 <
        ((76 : ℝ) / 33) ^ 2 *
          (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
    have hH : (0 : ℝ) < 76 / 33 := by norm_num
    have h₁sq : A₁ i ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      have hprod :
          0 < ((76 : ℝ) / 33 - |A₁ i|) *
            ((76 : ℝ) / 33 + |A₁ i|) :=
        mul_pos (sub_pos.mpr (hA₁ i))
          (add_pos_of_pos_of_nonneg hH (abs_nonneg _))
      nlinarith [sq_abs (A₁ i)]
    have h₂sq : A₂ i ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      have hprod :
          0 < ((76 : ℝ) / 33 - |A₂ i|) *
            ((76 : ℝ) / 33 + |A₂ i|) :=
        mul_pos (sub_pos.mpr (hA₂ i))
          (add_pos_of_pos_of_nonneg hH (abs_nonneg _))
      nlinarith [sq_abs (A₂ i)]
    have h₃sq : A₃ i ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      have hprod :
          0 < ((76 : ℝ) / 33 - |A₃ i|) *
            ((76 : ℝ) / 33 + |A₃ i|) :=
        mul_pos (sub_pos.mpr (hA₃ i))
          (add_pos_of_pos_of_nonneg hH (abs_nonneg _))
      nlinarith [sq_abs (A₃ i)]
    have h₄sq : A₄ i ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      have hprod :
          0 < ((76 : ℝ) / 33 - |A₄ i|) *
            ((76 : ℝ) / 33 + |A₄ i|) :=
        mul_pos (sub_pos.mpr (hA₄ i))
          (add_pos_of_pos_of_nonneg hH (abs_nonneg _))
      nlinarith [sq_abs (A₄ i)]
    have h₁prod :
        0 ≤ (((76 : ℝ) / 33) ^ 2 - A₁ i ^ 2) * A₁ i ^ 2 :=
      mul_nonneg (sub_nonneg.mpr h₁sq.le) (sq_nonneg _)
    have h₂prod :
        0 ≤ (((76 : ℝ) / 33) ^ 2 - A₂ i ^ 2) * A₂ i ^ 2 :=
      mul_nonneg (sub_nonneg.mpr h₂sq.le) (sq_nonneg _)
    have h₃prod :
        0 ≤ (((76 : ℝ) / 33) ^ 2 - A₃ i ^ 2) * A₃ i ^ 2 :=
      mul_nonneg (sub_nonneg.mpr h₃sq.le) (sq_nonneg _)
    have h₄prod :
        0 ≤ (((76 : ℝ) / 33) ^ 2 - A₄ i ^ 2) * A₄ i ^ 2 :=
      mul_nonneg (sub_nonneg.mpr h₄sq.le) (sq_nonneg _)
    have hsum_pos :
        0 < A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 := by
      rw [hphase_sq i]
      rcases hDcases with rfl | rfl
      · have hnonneg :
            0 ≤ (2 - T i) * (T i + 6) :=
          mul_nonneg (by linarith [(hTbound i).2])
            (by linarith [(hTbound i).1])
        nlinarith
      · have hnonneg :
            0 ≤ (T i + 2) * (6 - T i) :=
          mul_nonneg (by linarith [(hTbound i).1])
            (by linarith [(hTbound i).2])
        nlinarith
    by_cases h₁zero : A₁ i = 0
    · by_cases h₂zero : A₂ i = 0
      · by_cases h₃zero : A₃ i = 0
        · have h₄ne : A₄ i ≠ 0 := by
            intro h₄zero
            rw [h₁zero, h₂zero, h₃zero, h₄zero] at hsum_pos
            norm_num at hsum_pos
          have h₄prod_pos :
              0 < (((76 : ℝ) / 33) ^ 2 - A₄ i ^ 2) * A₄ i ^ 2 :=
            mul_pos (sub_pos.mpr h₄sq) (sq_pos_of_ne_zero h₄ne)
          nlinarith
        · have h₃prod_pos :
              0 < (((76 : ℝ) / 33) ^ 2 - A₃ i ^ 2) * A₃ i ^ 2 :=
            mul_pos (sub_pos.mpr h₃sq) (sq_pos_of_ne_zero h₃zero)
          nlinarith
      · have h₂prod_pos :
            0 < (((76 : ℝ) / 33) ^ 2 - A₂ i ^ 2) * A₂ i ^ 2 :=
          mul_pos (sub_pos.mpr h₂sq) (sq_pos_of_ne_zero h₂zero)
        nlinarith
    · have h₁prod_pos :
          0 < (((76 : ℝ) / 33) ^ 2 - A₁ i ^ 2) * A₁ i ^ 2 :=
        mul_pos (sub_pos.mpr h₁sq) (sq_pos_of_ne_zero h₁zero)
      nlinarith
  have hsum_phase :
      (∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4)) <
        ((76 : ℝ) / 33) ^ 2 *
          ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => hpoint i)
  have hsum_sq :
      (∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2)) =
        (12 + s) * N := by
    simp_rw [hphase_sq]
    simp only [Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hTmean, hTsq]
    dsimp only [N]
    ring
  have hsum_four :
      (∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4)) =
        164 * N + 12 * D * (∑ i, T i ^ 3) -
          24 * (∑ i, T i ^ 2) - ∑ i, T i ^ 4 := by
    simp_rw [hphase_four]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hTmean]
    dsimp only [N]
    ring
  rw [hsum_sq, hsum_four, hTsq] at hsum_phase
  rcases hs with rfl | rfl | rfl
  · have hpoint_sq (i : I) : T i ^ 2 = 3 := hs_one rfl i
    have hcube :
        ∑ i, T i ^ 3 = 0 := by
      have hcube_point (i : I) : T i ^ 3 = 3 * T i := by
        calc
          T i ^ 3 = T i ^ 2 * T i := by ring
          _ = 3 * T i := by rw [hpoint_sq]
      simp_rw [hcube_point, ← Finset.mul_sum, hTmean, mul_zero]
    have hfour :
        ∑ i, T i ^ 4 = 9 * N := by
      have hfour_point (i : I) : T i ^ 4 = 9 := by
        calc
          T i ^ 4 = (T i ^ 2) ^ 2 := by ring
          _ = 9 := by rw [hpoint_sq]; norm_num
      simp_rw [hfour_point]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]
      ring
    rw [hcube, hfour] at hsum_phase
    norm_num at hsum_phase
    nlinarith
  · have hcubic :
        -2 * N ≤ D * ∑ i, T i ^ 3 := by
      rcases hDcases with rfl | rfl
      · simpa only [one_mul] using
          centered_cubic_average_lower T hTbound hTmean
      · have hupper :=
          centered_cubic_average_upper T hTbound hTmean
        dsimp only [N] at hupper ⊢
        nlinarith
    have hfour :
        ∑ i, T i ^ 4 ≤ 8 * N := by
      have hpoint_four (i : I) : T i ^ 4 ≤ 4 * T i ^ 2 := by
        have := mul_nonneg
          (sq_nonneg (T i))
          (show 0 ≤ 4 - T i ^ 2 by
            nlinarith [(hTbound i).1, (hTbound i).2])
        nlinarith
      calc
        ∑ i, T i ^ 4 ≤ ∑ i, 4 * T i ^ 2 :=
          Finset.sum_le_sum fun i _ => hpoint_four i
        _ = 4 * ∑ i, T i ^ 2 := by rw [Finset.mul_sum]
        _ = 8 * N := by rw [hTsq]; ring
    norm_num at hsum_phase
    nlinarith
  · have hcubic :
        -2 * N ≤ D * ∑ i, T i ^ 3 := by
      rcases hDcases with rfl | rfl
      · simpa only [one_mul] using
          centered_cubic_average_lower T hTbound hTmean
      · have hupper :=
          centered_cubic_average_upper T hTbound hTmean
        dsimp only [N] at hupper ⊢
        nlinarith
    have hfour :
        ∑ i, T i ^ 4 ≤ 4 * N := by
      have hpoint_four (i : I) : T i ^ 4 ≤ 4 * T i ^ 2 := by
        have := mul_nonneg
          (sq_nonneg (T i))
          (show 0 ≤ 4 - T i ^ 2 by
            nlinarith [(hTbound i).1, (hTbound i).2])
        nlinarith
      calc
        ∑ i, T i ^ 4 ≤ ∑ i, 4 * T i ^ 2 :=
          Finset.sum_le_sum fun i _ => hpoint_four i
        _ = 4 * ∑ i, T i ^ 2 := by rw [Finset.mul_sum]
        _ = 4 * N := by rw [hTsq]; ring
    norm_num at hsum_phase
    nlinarith

theorem primitive_five_two_pair_family_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (D s : ℝ) (y z : I → ℂ)
    (hD : D ^ 2 = 1)
    (hs : s = 1 ∨ s = 2 ∨ s = 3)
    (hy : ∀ i, IsPrimitiveRoot (y i) 5)
    (hz : ∀ i, Complex.normSq (z i) = 1)
    (hTmean : ∑ i, (z i + star (z i)).re = 0)
    (hskew :
      ∑ i, Complex.normSq (z i - star (z i)) =
        s * Fintype.card I)
    (hskew_one :
      s = 1 → ∀ i, Complex.normSq (z i - star (z i)) = 1)
    (h₁ : ∀ i,
      ‖(y i + y i ^ 4) * D +
          y i ^ 2 * z i + y i ^ 3 * star (z i)‖ <
        (76 : ℝ) / 33)
    (h₂ : ∀ i,
      ‖(y i ^ 2 + y i ^ 3) * D +
          y i ^ 4 * z i + y i * star (z i)‖ <
        (76 : ℝ) / 33)
    (h₃ : ∀ i,
      ‖(y i ^ 3 + y i ^ 2) * D +
          y i * z i + y i ^ 4 * star (z i)‖ <
        (76 : ℝ) / 33)
    (h₄ : ∀ i,
      ‖(y i ^ 4 + y i) * D +
          y i ^ 3 * z i + y i ^ 2 * star (z i)‖ <
        (76 : ℝ) / 33) :
    False := by
  let T : I → ℝ := fun i => (z i + star (z i)).re
  let A₁c : I → ℂ := fun i =>
    (y i + y i ^ 4) * D +
      y i ^ 2 * z i + y i ^ 3 * star (z i)
  let A₂c : I → ℂ := fun i =>
    (y i ^ 2 + y i ^ 3) * D +
      y i ^ 4 * z i + y i * star (z i)
  let A₃c : I → ℂ := fun i =>
    (y i ^ 3 + y i ^ 2) * D +
      y i * z i + y i ^ 4 * star (z i)
  let A₄c : I → ℂ := fun i =>
    (y i ^ 4 + y i) * D +
      y i ^ 3 * z i + y i ^ 2 * star (z i)
  let A₁ : I → ℝ := fun i => (A₁c i).re
  let A₂ : I → ℝ := fun i => (A₂c i).re
  let A₃ : I → ℝ := fun i => (A₃c i).re
  let A₄ : I → ℝ := fun i => (A₄c i).re
  have hstar_y (i : I) : star (y i) = y i ^ 4 :=
    primitive_five_unit_star (hy i)
  have hy5 (i : I) : y i ^ 5 = 1 := (hy i).pow_eq_one
  have hstar_y2 (i : I) : star (y i ^ 2) = y i ^ 3 := by
    rw [star_pow, hstar_y]
    calc
      (y i ^ 4) ^ 2 = y i ^ 5 * y i ^ 3 := by ring
      _ = y i ^ 3 := by rw [hy5, one_mul]
  have hstar_y3 (i : I) : star (y i ^ 3) = y i ^ 2 := by
    rw [star_pow, hstar_y]
    calc
      (y i ^ 4) ^ 3 = (y i ^ 5) ^ 2 * y i ^ 2 := by ring
      _ = y i ^ 2 := by rw [hy5, one_pow, one_mul]
  have hstar_y4 (i : I) : star (y i ^ 4) = y i := by
    rw [star_pow, hstar_y]
    calc
      (y i ^ 4) ^ 4 = (y i ^ 5) ^ 3 * y i := by ring
      _ = y i := by rw [hy5, one_pow, one_mul]
  have hTstar (i : I) :
      star (z i + star (z i)) = z i + star (z i) := by
    rw [star_add, star_star]
    ring
  have hstar_D : star (D : ℂ) = (D : ℂ) := by
    simp
  have hA₁star (i : I) : star (A₁c i) = A₁c i := by
    dsimp only [A₁c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y i, hstar_y2 i, hstar_y3 i, hstar_y4 i, hstar_D, star_star]
    ring
  have hA₂star (i : I) : star (A₂c i) = A₂c i := by
    dsimp only [A₂c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y i, hstar_y2 i, hstar_y3 i, hstar_y4 i, hstar_D, star_star]
    ring
  have hA₃star (i : I) : star (A₃c i) = A₃c i := by
    dsimp only [A₃c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y i, hstar_y2 i, hstar_y3 i, hstar_y4 i, hstar_D, star_star]
    ring
  have hA₄star (i : I) : star (A₄c i) = A₄c i := by
    dsimp only [A₄c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y i, hstar_y2 i, hstar_y3 i, hstar_y4 i, hstar_D, star_star]
    ring
  have hTeq (i : I) :
      z i + star (z i) = ((T i : ℝ) : ℂ) := by
    exact (Complex.conj_eq_iff_re.mp (hTstar i)).symm
  have hA₁eq (i : I) : A₁c i = ((A₁ i : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₁star i)).symm
  have hA₂eq (i : I) : A₂c i = ((A₂ i : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₂star i)).symm
  have hA₃eq (i : I) : A₃c i = ((A₃ i : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₃star i)).symm
  have hA₄eq (i : I) : A₄c i = ((A₄ i : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₄star i)).symm
  have hTbound (i : I) : -2 ≤ T i ∧ T i ≤ 2 := by
    have hzi := hz i
    rw [Complex.normSq_apply] at hzi
    have hTre : T i = 2 * (z i).re := by
      dsimp only [T]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    constructor <;> rw [hTre] <;>
      nlinarith [sq_nonneg ((z i).re - 1), sq_nonneg ((z i).re + 1),
        sq_nonneg (z i).im, hzi]
  have hskew_point (i : I) :
      Complex.normSq (z i - star (z i)) = 4 - T i ^ 2 := by
    rw [Complex.normSq_apply]
    dsimp only [T]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    have hzi := hz i
    rw [Complex.normSq_apply] at hzi
    nlinarith [hzi]
  have hTsq :
      ∑ i, T i ^ 2 = (4 - s) * Fintype.card I := by
    simp_rw [hskew_point] at hskew
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hskew
    nlinarith
  have hs_one' (hs1 : s = 1) (i : I) : T i ^ 2 = 3 := by
    have hone := hskew_one hs1 i
    rw [hskew_point] at hone
    linarith
  have hphase_sq (i : I) :
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        16 - 4 * D * T i - T i ^ 2 := by
    have h :=
      primitive_five_two_pair_square_identity (hy i) (hz i) D hD
    dsimp only at h
    change A₁c i ^ 2 + A₂c i ^ 2 + A₃c i ^ 2 + A₄c i ^ 2 =
      16 - 4 * D * (z i + star (z i)) -
        (z i + star (z i)) ^ 2 at h
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hTeq] at h
    exact_mod_cast h
  have hphase_four (i : I) :
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        164 + 12 * D * T i ^ 3 - 24 * T i ^ 2 -
          72 * D * T i - T i ^ 4 := by
    have h :=
      primitive_five_two_pair_fourth_identity (hy i) (hz i) D hD
    dsimp only at h
    change A₁c i ^ 4 + A₂c i ^ 4 + A₃c i ^ 4 + A₄c i ^ 4 =
      164 + 12 * D * (z i + star (z i)) ^ 3 -
        24 * (z i + star (z i)) ^ 2 -
        72 * D * (z i + star (z i)) -
        (z i + star (z i)) ^ 4 at h
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hTeq] at h
    exact_mod_cast h
  apply fifth_fourier_average_contradiction
    D s T A₁ A₂ A₃ A₄ hD hs hTbound
  · simpa only [T] using hTmean
  · exact hTsq
  · exact hs_one'
  · exact hphase_sq
  · exact hphase_four
  · intro i
    exact (Complex.abs_re_le_norm (A₁c i)).trans_lt
      (by simpa only [A₁c] using h₁ i)
  · intro i
    exact (Complex.abs_re_le_norm (A₂c i)).trans_lt
      (by simpa only [A₂c] using h₂ i)
  · intro i
    exact (Complex.abs_re_le_norm (A₃c i)).trans_lt
      (by simpa only [A₃c] using h₃ i)
  · intro i
    exact (Complex.abs_re_le_norm (A₄c i)).trans_lt
      (by simpa only [A₄c] using h₄ i)

end Submission.SmallFiveFourier
