import Mathlib
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

-- Adapted in part from LOT tree oai_078_bochner_riesz_three, obligation o141,
-- branch x0512, commit70ad0d9, file
-- Submission/Obl/br3_rw_ahlfors_two_scale_gain/SpreadPowers.lean.
-- Its floor_ninth_lower, square_rpow, gain_of_bound, and power_budgets
-- are adapted below;
-- the last constant is enlarged from1152 to9216 for x0698's spread-bush core.
-- The numerical interface, integer budgets, and preparation below are own code.
namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.CorePowers

open Submission.Lib.BR3AffineGain.SamplingCore (exists_small_power)

/-- Taking a floor and then one ninth retains a fixed fraction of a
sufficiently large real parameter. -/
theorem floor_ninth_lower {z : ℝ} (hz : 36 ≤ z) :
    z / 36 ≤ ((⌊z⌋₊ / 9 : ℕ) : ℝ) ∧ 0 < ⌊z⌋₊ / 9 := by
  have hn : 36 ≤ ⌊z⌋₊ := Nat.le_floor hz
  have hq : 0 < ⌊z⌋₊ / 9 := by omega
  have hmod := Nat.mod_lt ⌊z⌋₊ (show 0 < 9 by omega)
  have hdiv := Nat.mod_add_div ⌊z⌋₊ 9
  have hnat : ⌊z⌋₊ ≤ 9 * (⌊z⌋₊ / 9) + 8 := by omega
  have hnatR : (⌊z⌋₊ : ℝ) ≤ 9 * (⌊z⌋₊ / 9 : ℕ) + 8 := by exact_mod_cast hnat
  have hqR : (1 : ℝ) ≤ (⌊z⌋₊ / 9 : ℕ) := by exact_mod_cast hq
  have hfloor := Nat.lt_floor_add_one z
  exact ⟨by linarith, hq⟩

private theorem square_rpow {r : ℝ} (hr : 0 < r) (v : ℝ) :
    (r * r) ^ v = r ^ (2 * v) := by
  rw [Real.mul_rpow hr.le hr.le, ← Real.rpow_add hr]
  congr 1
  ring


/-- The exact numerical hypotheses in the spread-bush core, with a lower
bound for its retained integer. -/
structure NumericalBudgets (r H A K s s' d ηz ηa : ℝ) (J n : ℕ) : Prop where
  row : (n : ℝ) ≤ 1 / (128 * J * A * (2 * r) ^ s)
  positive : 0 < n / 9
  retained : 1 / (9216 * H ^ 3 * r ^ s) ≤ ((n / 9 : ℕ) : ℝ)
  slope : max A 1 * 9 ^ s * A * r ^ (-s) ≤ r ^ (-ηz) * ((n / 9 : ℕ) : ℝ)
  point : A * 3 ^ d * 2026 * (2 * (64 * J)) * 54 ≤ r ^ (-ηz) / A
  coarse : 288 * ((J : ℝ) * J) *
    max (2 * J * A) (128 * J * max K 1 * 2 ^ s') ≤ (5 * r) ^ (-ηa)

/-- A polynomial envelope suffices for all finite constants in gain_core. -/
theorem integer_budgets {r H A K s s' d ηz ηa : ℝ}
    (hr : 0 < r) (hH : 1 ≤ H) (hA : 0 < A) (hAH : A ≤ H)
    (hKH : K ≤ H) (hs1 : s ≤ 1) (hs'1 : s' ≤ 1) (hd2 : d ≤ 2)
    (J : ℕ) (hJ : 0 < J) (hJH : (J : ℝ) ≤ H)
    (hfloor : 9216 * H ^ 2 * r ^ s ≤ 1)
    (hpoint : 130000000 * H ^ 4 * r ^ ηz ≤ 1)
    (hcoarse : 73728 * H ^ 4 * (5 * r) ^ ηa ≤ 1) :
    ∃ n : ℕ, NumericalBudgets r H A K s s' d ηz ηa J n := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hJ0 : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have h2s : (2 : ℝ) ^ s ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 2 := Real.rpow_one _
  have h2s' : (2 : ℝ) ^ s' ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs'1
      _ = 2 := Real.rpow_one _
  have h9s : (9 : ℝ) ^ s ≤ 9 := by
    calc
      _ ≤ (9 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 9 := Real.rpow_one _
  have h3d : (3 : ℝ) ^ d ≤ 9 := by
    calc
      _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 9 := by norm_num
  let den := 128 * (J : ℝ) * A * (2 * r) ^ s
  have hden : 0 < den := by dsimp [den]; positivity
  have hdenup : den ≤ 256 * H ^ 2 * r ^ s := by
    dsimp [den]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    calc
      _ ≤ 128 * H * H * (2 * r ^ s) := by gcongr
      _ = _ := by ring
  have hlarge : 36 ≤ 1 / den := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hdenup, hfloor]
  obtain ⟨hnbot, hnpos⟩ := floor_ninth_lower hlarge
  let n := ⌊1 / den⌋₊
  have hnrow : (n : ℝ) ≤ 1 / den := Nat.floor_le (by positivity)
  have hnbot' : 1 / (9216 * H ^ 2 * r ^ s) ≤ ((n / 9 : ℕ) : ℝ) := by
    apply le_trans _ hnbot
    calc
      _ ≤ 1 / (36 * den) := one_div_le_one_div_of_le (by positivity) (by nlinarith only [hdenup])
      _ = (1 / den) / 36 := by ring
  have hHsq : H ^ 2 ≤ H ^ 3 := by nlinarith [sq_nonneg H]
  have hret : 1 / (9216 * H ^ 3 * r ^ s) ≤ ((n / 9 : ℕ) : ℝ) := by
    apply le_trans _ hnbot'
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hmaxA : max A 1 ≤ H := max_le hAH hH
  refine ⟨n, ⟨hnrow, hnpos, hret, ?_, ?_, ?_⟩⟩
  · have hprod : 82944 * H ^ 4 * r ^ ηz ≤ 1 := by
      have hpow : 0 ≤ H ^ 4 * r ^ ηz := by positivity
      nlinarith only [hpoint, hpow]
    have hrat : max A 1 * 9 ^ s * A * r ^ (-s) ≤
        r ^ (-ηz) / (9216 * H ^ 2 * r ^ s) := by
      apply (le_div_iff₀ (by positivity : 0 < 9216 * H ^ 2 * r ^ s)).mpr
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hr ηz)).mp
      calc
        _ ≤ (H * 9 * H * r ^ (-s)) * (9216 * H ^ 2 * r ^ s) * r ^ ηz := by gcongr
        _ = (82944 * H ^ 4 * r ^ ηz) * (r ^ (-s) * r ^ s) := by ring
        _ = 82944 * H ^ 4 * r ^ ηz := by rw [← Real.rpow_add hr]; simp
        _ ≤ 1 := hprod
        _ = _ := by rw [← Real.rpow_add hr]; simp
    exact hrat.trans (by simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hnbot' (Real.rpow_nonneg hr.le (-ηz)))
  · have hHcube : H ^ 3 ≤ H ^ 4 := by nlinarith [pow_nonneg hH0.le 3]
    have hprod : 126033408 * H ^ 3 * r ^ ηz ≤ 1 := by
      have hpow : 0 ≤ H ^ 3 * r ^ ηz := by positivity
      have hh : H ^ 3 * r ^ ηz ≤ H ^ 4 * r ^ ηz := by gcongr
      nlinarith only [hpoint, hpow, hh]
    apply (le_div_iff₀ hA).mpr
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hr ηz)).mp
    calc
      _ ≤ (H * 9 * 2026 * (2 * (64 * H)) * 54) * H * r ^ ηz := by gcongr
      _ = 126033408 * H ^ 3 * r ^ ηz := by ring
      _ ≤ 1 := hprod
      _ = _ := by rw [← Real.rpow_add hr]; simp
  · have hmax : max (2 * J * A) (128 * J * max K 1 * 2 ^ s') ≤ 256 * H ^ 2 := by
      apply max_le
      · calc
          _ ≤ 2 * H * H := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg H]
      · have hmaxK : max K 1 ≤ H := max_le hKH hH
        calc
          _ ≤ 128 * H * H * 2 := by gcongr
          _ = _ := by ring
    have hbound : 288 * ((J : ℝ) * J) *
        max (2 * J * A) (128 * J * max K 1 * 2 ^ s') ≤ 73728 * H ^ 4 := by
      calc
        _ ≤ 288 * (H * H) * (256 * H ^ 2) := by gcongr
        _ = _ := by ring
    apply hbound.trans
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (by positivity : 0 < 5 * r) ηa)).mp
    simpa only [← Real.rpow_add (by positivity : 0 < 5 * r), neg_add_cancel,
      Real.rpow_zero] using hcoarse

/-- The explicit count of the assembled spread theorem gives a fixed
gain for ANY strict raised-pair rate t'>t. The two output losses are
(t'-t)/16, with all fixed coefficients absorbed by power_budgets. -/
theorem gain_of_bound {r ε s t t' ca ca' m q L : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hgap : t < t')
    (hε : ε ≤ (t' - t) / 128) (hca : 0 < ca) (hca' : 0 < ca') (hm : 0 ≤ m)
    (hq : 1 / (9216 * (r ^ (-ε)) ^ 3 * r ^ s) ≤ q)
    (hcoef : r ^ ((t' - t) / 4) ≤
      ca * ca' * (5 : ℝ) ^ (-t' + (t' - t) / 16) / (2592 * 9216))
    (H : (r * r) ^ (ε / 2) * r ^ s * m *
      (ca * r ^ (-t + (t' - t) / 16)) *
      (ca' * (5 * r) ^ (-t' + (t' - t) / 16)) * q / 2592 ≤ L) :
    (r * r) ^ (-(t + (t' - t) / 4)) * m ≤ L := by
  let gap := t' - t
  let C := ca * ca' * (5 : ℝ) ^ (-t' + gap / 16) / (2592 * 9216)
  let v := -(t + t') + gap / 8 + 4 * ε
  have hpow : r ^ v * (r ^ (-ε)) ^ 3 =
      r ^ ε * r ^ (-t + gap / 16) * r ^ (-t' + gap / 16) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    dsimp [v]
    ring
  have hformula : C * r ^ v * m =
      (r * r) ^ (ε / 2) * r ^ s * m *
      (ca * r ^ (-t + gap / 16)) *
      (ca' * (5 * r) ^ (-t' + gap / 16)) *
        (1 / (9216 * (r ^ (-ε)) ^ 3 * r ^ s)) / 2592 := by
    rw [square_rpow hr, show 2 * (ε / 2) = ε by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hr.le]
    dsimp only [C]
    field_simp [(Real.rpow_pos_of_pos hr (-ε)).ne', (Real.rpow_pos_of_pos hr s).ne']
    rw [show (-(16 * t) + gap) / 16 = -t + gap / 16 by ring,
      show (-(t' * 16) + gap) / 16 = -t' + gap / 16 by ring]
    linear_combination m * hpow
  have hbound : C * r ^ v * m ≤ L := by
    apply le_trans _ H
    rw [hformula]
    dsimp only [gap]
    gcongr
  have htarget : (r * r) ^ (-(t + gap / 4)) ≤ C * r ^ v := by
    calc
      _ ≤ r ^ (gap / 4) * r ^ v := by
        rw [square_rpow hr, ← Real.rpow_add hr]
        apply Real.rpow_le_rpow_of_exponent_ge hr hr1
        dsimp only [gap, v] at *
        linarith
      _ ≤ C * r ^ v := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le _)
  exact (mul_le_mul_of_nonneg_right htarget hm).trans hbound


/-- All loss and scale budgets precede the finite populations. The output
epsilon is measured at the coarse scale r; the source tolerance at r^2
is epsilon/2. The last inequality absorbs the fixed output coefficient. -/
theorem power_budgets {s ηa ηa' gap C r₀ : ℝ}
    (hs : 0 < s) (hηa : 0 < ηa) (hηa' : 0 < ηa') (hgap : 0 < gap)
    (hC : 0 < C) (hr₀ : 0 < r₀) :
    ∃ ε D : ℝ, 0 < ε ∧ ε ≤ gap / 128 ∧ 0 < D ∧
      ∀ r : ℝ, 0 < r → r < D →
      r < r₀ ∧ r < 1 / 8 ∧ 1 ≤ r ^ (-ε) ∧
      9216 * (r ^ (-ε)) ^ 2 * r ^ s ≤ 1 ∧
      130000000 * (r ^ (-ε)) ^ 4 * r ^ ηa ≤ 1 ∧
      73728 * (r ^ (-ε)) ^ 4 * (5 * r) ^ ηa' ≤ 1 ∧
      r ^ (gap / 4) ≤ C := by
  let ε := min (s / 100) (min (ηa / 100) (min (ηa' / 100) (gap / 128)))
  have hε : 0 < ε := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεs : ε ≤ s / 100 := min_le_left _ _
  have hεa : ε ≤ ηa / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hεa' : ε ≤ ηa' / 100 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεgap : ε ≤ gap / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D₀, hD₀, H₀⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := s - 2 * ε) (C := 9216) (by linarith) (by norm_num)
  obtain ⟨D₁, hD₁, H₁⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ηa - 4 * ε) (C := 130000000) (by linarith) (by norm_num)
  obtain ⟨D₂, hD₂, H₂⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ηa' - 4 * ε) (C := 73728 * (5 : ℝ) ^ ηa') (by linarith) (by positivity)
  obtain ⟨D₃, hD₃, H₃⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := gap / 4) (C := 1 / C) (by positivity) (by positivity)
  let D := min (min D₀ D₁) (min (min D₂ D₃) (min r₀ (1 / 8)))
  have hD : 0 < D := lt_min (lt_min hD₀ hD₁)
    (lt_min (lt_min hD₂ hD₃) (lt_min hr₀ (by norm_num)))
  refine ⟨ε, D, hε, hεgap, hD, ?_⟩
  intro r hr hrD
  have hrD₀ : r < D₀ := hrD.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrD₁ : r < D₁ := hrD.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrD₂ : r < D₂ := hrD.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrD₃ : r < D₃ := hrD.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrr₀ : r < r₀ := hrD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr8 : r < 1 / 8 := hrD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hn (n : ℕ) (v : ℝ) :
      (r ^ (-ε)) ^ n * r ^ v = r ^ (v - (n : ℝ) * ε) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  refine ⟨hrr₀, hr8,
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr (by linarith) (by linarith),
    ?_, ?_, ?_, ?_⟩
  · calc
      _ = 9216 * r ^ (s - 2 * ε) := by rw [mul_assoc, hn]; norm_num
      _ ≤ 1 := H₀ r hr hrD₀
  · calc
      _ = 130000000 * r ^ (ηa - 4 * ε) := by rw [mul_assoc, hn]; norm_num
      _ ≤ 1 := H₁ r hr hrD₁
  · calc
      _ = (73728 * (5 : ℝ) ^ ηa') * ((r ^ (-ε)) ^ 4 * r ^ ηa') := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hr.le]
        ring
      _ = (73728 * (5 : ℝ) ^ ηa') * r ^ (ηa' - 4 * ε) := by rw [hn]; norm_num
      _ ≤ 1 := H₂ r hr hrD₂
  · have H := H₃ r hr hrD₃
    have H' : r ^ (gap / 4) / C ≤ 1 := by simpa only [one_div_mul_eq_div] using H
    exact (div_le_one hC).mp H'


/-- Choose the spread core's errors before all populations, integer menus,
and input loss constants. Its output absorbs the coefficient of gain_core. -/
theorem prepare {s s' d t t' ηz ηa cz ca r₀ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hs'1 : s' ≤ 1) (hd2 : d ≤ 2)
    (hgap : t < t') (hηz : 0 < ηz) (hηa : 0 < ηa)
    (hcz : 0 < cz) (hca : 0 < ca) (hr₀ : 0 < r₀) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ r : ℝ, 0 < r → r < D →
      r < r₀ ∧ r < 1 / 8 ∧
      ∀ A K : ℝ, 0 < A → A ≤ r ^ (-ε) → K ≤ r ^ (-ε) →
      ∀ J : ℕ, 0 < J → (J : ℝ) ≤ r ^ (-ε) →
      ∃ n : ℕ, NumericalBudgets r (r ^ (-ε)) A K s s' d ηz ηa J n ∧
        ∀ m L : ℝ, 0 ≤ m →
          (r * r) ^ (ε / 2) * r ^ s * m *
            (cz * r ^ (-t + (t' - t) / 16)) *
            (ca * (5 * r) ^ (-t' + (t' - t) / 16)) * ((n / 9 : ℕ) : ℝ) / 2592 ≤ L →
          (r * r) ^ (-(t + (t' - t) / 4)) * m ≤ L := by
  let C := cz * ca * (5 : ℝ) ^ (-t' + (t' - t) / 16) / (2592 * 9216)
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨ε, D, hε, hεgap, hD, Hsmall⟩ :=
    power_budgets hs hηz hηa (sub_pos.mpr hgap) hC hr₀
  refine ⟨ε, D, hε, hD, ?_⟩
  intro r hr hrD
  obtain ⟨hrr₀, hr8, hH, hfloor, hpoint, hcoarse, hcoef⟩ := Hsmall r hr hrD
  refine ⟨hrr₀, hr8, ?_⟩
  intro A K hA hAH hKH J hJ hJH
  obtain ⟨n, hN⟩ := integer_budgets hr hH hA hAH hKH hs1 hs'1 hd2 J hJ hJH
    hfloor hpoint hcoarse
  refine ⟨n, hN, ?_⟩
  intro m L hm HL
  exact gain_of_bound hr (by linarith) hgap hεgap hcz hca hm hN.retained hcoef HL

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.CorePowers
