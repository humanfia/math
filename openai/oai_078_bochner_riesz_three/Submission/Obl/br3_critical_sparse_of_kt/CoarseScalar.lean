import Mathlib

namespace Submission.Obl.br3_critical_sparse_of_kt

theorem rpow_neg_one_add {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ (-1 + a) = x ^ a / x := by
  rw [show -1 + a = a - 1 by ring, Real.rpow_sub hx, Real.rpow_one]

theorem rpow_two_sub {x : ℝ} (hx : 0 < x) (s : ℝ) :
    x ^ (2 - s) = x ^ (2 : ℕ) / x ^ s := by
  rw [Real.rpow_sub hx, Real.rpow_ofNat]

theorem rpow_neg_one_sub_add {x : ℝ} (hx : 0 < x) (s a : ℝ) :
    x ^ (-1 - s + a) = x ^ a / (x * x ^ s) := by
  rw [show -1 - s + a = a - (1 + s) by ring, Real.rpow_sub hx,
    Real.rpow_add hx, Real.rpow_one]

theorem rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ (a / 2)) ^ (2 : ℕ) = x ^ a := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  push_cast
  ring

theorem coarse_sqrt_bound {H B t δ R p m l n q u v : ℝ}
    (hH : 1 ≤ H) (hB : 1 ≤ B) (ht : 0 < t) (hδ : 0 < δ)
    (hR : 0 < R) (hp : 0 ≤ p) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hn : 0 < n) (hq : 0 ≤ q) (hu : 0 < u) (hv : 0 < v)
    (hqu : q ^ 2 ≤ u)
    (hline : l ≤ t ^ 2 / H ^ 4 * (q ^ 2 / δ) * m)
    (hcover : t ^ 2 * u ≤ (9 * H) ^ 5 * n * R * v) :
    Real.sqrt ((H * B ^ 2 * (R ^ 2 / v) * p) *
      ((2 * B + 2) ^ 2 * l / n) * p * l / (B * R)) ≤
        243 * B * (2 * B + 2) * t * q / δ * R * p * m := by
  have hH0 : 0 < H := by linarith
  have hB0 : 0 < B := by linarith
  have hden : 0 < t ^ 2 * u := by positivity
  have hinv : 1 / n ≤ (9 * H) ^ 5 * R * v / (t ^ 2 * u) := by
    apply (div_le_div_iff₀ hn hden).mpr
    nlinarith only [hcover]
  have hHinv : 1 / H ^ 2 ≤ 1 := by
    apply (div_le_one (by positivity : 0 < H ^ 2)).mpr
    exact one_le_pow₀ hH
  have hratio : q ^ 4 / u ≤ q ^ 2 := by
    apply (div_le_iff₀ hu).mpr
    nlinarith [mul_le_mul_of_nonneg_left hqu (sq_nonneg q)]
  have hlsq : l ^ 2 ≤ (t ^ 2 / H ^ 4 * (q ^ 2 / δ) * m) ^ 2 :=
    (sq_le_sq₀ hl (by positivity)).mpr hline
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (H * B ^ 2 * (R ^ 2 / v) * p) *
        ((2 * B + 2) ^ 2 * l / n) * p * l / R := by
      apply div_le_div_of_nonneg_left (by positivity) hR
      exact le_mul_of_one_le_left hR.le hB
    _ = (H * B ^ 2 * (2 * B + 2) ^ 2 * R * p ^ 2 / v) * l ^ 2 * (1 / n) := by
      field_simp
    _ ≤ (H * B ^ 2 * (2 * B + 2) ^ 2 * R * p ^ 2 / v) *
        (t ^ 2 / H ^ 4 * (q ^ 2 / δ) * m) ^ 2 *
          ((9 * H) ^ 5 * R * v / (t ^ 2 * u)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hlsq (by positivity)) hinv (by positivity) (by positivity)
    _ = (59049 * B ^ 2 * (2 * B + 2) ^ 2 * t ^ 2 * R ^ 2 * p ^ 2 * m ^ 2 / δ ^ 2) *
        (1 / H ^ 2) * (q ^ 4 / u) := by
      field_simp
      ring
    _ ≤ (59049 * B ^ 2 * (2 * B + 2) ^ 2 * t ^ 2 * R ^ 2 * p ^ 2 * m ^ 2 / δ ^ 2) *
        1 * q ^ 2 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hHinv (by positivity)) hratio (by positivity) (by positivity)
    _ = _ := by ring

theorem fine_sqrt_bound {H B D t δ p m l q : ℝ}
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hp : 0 ≤ p) (hm : 0 ≤ m) (hl : 0 ≤ l) (hq : 0 ≤ q)
    (hprod : 1 ≤ H ^ 2 * δ ^ 2 * p * m)
    (hline : l ≤ t ^ 2 / H ^ 4 * (q ^ 2 / δ) * m) :
    Real.sqrt (D ^ 2 * p * l / (B * δ)) ≤ D * t * q * p * m := by
  have hH0 : 0 < H := by linarith
  have hB0 : 0 < B := by linarith
  have hHH : H ^ 2 ≤ H ^ 4 := by nlinarith [one_le_pow₀ (n := 2) hH]
  have hprod4 : 1 ≤ H ^ 4 * δ ^ 2 * p * m :=
    hprod.trans (by gcongr)
  have hmass : l ≤ t ^ 2 * q ^ 2 * δ * p * m ^ 2 := by
    calc
      _ ≤ t ^ 2 / H ^ 4 * (q ^ 2 / δ) * m := hline
      _ ≤ (t ^ 2 / H ^ 4 * (q ^ 2 / δ) * m) *
          (H ^ 4 * δ ^ 2 * p * m) :=
        le_mul_of_one_le_right (by positivity) hprod4
      _ = _ := by field_simp
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ D ^ 2 * p * l / δ := by
      exact div_le_div_of_nonneg_left (by positivity) hδ
        (le_mul_of_one_le_left hδ.le hB)
    _ ≤ D ^ 2 * p * (t ^ 2 * q ^ 2 * δ * p * m ^ 2) / δ := by gcongr
    _ = (D * t * q * p * m) ^ 2 := by field_simp

end Submission.Obl.br3_critical_sparse_of_kt
