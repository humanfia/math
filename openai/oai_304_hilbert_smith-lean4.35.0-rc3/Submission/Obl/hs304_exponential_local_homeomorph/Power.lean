import Submission.Obl.hs304_exponential_local_homeomorph.Basic
import Submission.Obl.hs304_exponential_trotter_defect.Product

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Submission.Obl.hs304_exponential_trotter_defect

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Absorbing the product-power defect gives a uniform inverse estimate for
small powers. The product-power estimate was accepted with o057. -/
theorem exists_inverse_power_bound {l : GroupNorm G} {R C : ℝ}
    (hl : GaugeData l R C) :
    ∃ s A : ℝ, 0 < s ∧ 0 < A ∧ ∀ (x y : G) (n : ℕ),
      (n : ℝ) * l x < s → (n : ℝ) * l y < s →
      (n : ℝ) * l (x⁻¹ * y) ≤ A * l ((x ^ n)⁻¹ * y ^ n) := by
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hl.constant_ge_one
  let S := R / 8
  have hS : 0 < S := div_pos hl.radius_pos (by norm_num)
  let B := (1 + C * S) * C
  have hB : 0 < B := by dsimp [B]; positivity
  let s := min (S / 2) (1 / (2 * C * B))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  refine ⟨s, 2 * C, hs, by positivity, fun x y n hx hy => ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let z := x⁻¹ * y
  have hxz : x * z = y := by dsimp [z]; group
  have hz : (n : ℝ) * l z < 2 * s := by
    have ht := map_mul_le_add l x⁻¹ y
    rw [map_inv_eq_map] at ht
    have ht' := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    change (n : ℝ) * l z ≤ _ at ht'
    nlinarith
  have hsS : 2 * s ≤ S := by
    have h := min_le_left (S / 2) (1 / (2 * C * B))
    change s ≤ S / 2 at h
    linarith
  have hSR : S < R := by dsimp [S]; linarith [hl.radius_pos]
  have hzpow : ∀ i : ℕ, i ≤ n → l (z ^ i) < R := by
    intro i hi
    calc
      l (z ^ i) ≤ (i : ℝ) * l z := length_pow_le l z i
      _ ≤ (n : ℝ) * l z :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (apply_nonneg l z)
      _ < 2 * s := hz
      _ ≤ S := hsS
      _ < R := hSR
  have hprod := product_power_defect l hC.le hl.commutator hnpos
    (a := x) (b := z) (S := S)
    (hx.le.trans (by linarith [hsS])) (hz.le.trans hsS)
    (by dsimp [S]; linarith [hl.radius_pos])
  rw [hxz] at hprod
  change l ((x ^ n * z ^ n)⁻¹ * y ^ n) ≤
    B * ((n : ℝ) * l x) * ((n : ℝ) * l z) at hprod
  have htri : l (z ^ n) ≤ l ((x ^ n)⁻¹ * y ^ n) +
      l ((x ^ n * z ^ n)⁻¹ * y ^ n) := by
    calc
      l (z ^ n) = l (((x ^ n)⁻¹ * y ^ n) *
          (((x ^ n * z ^ n)⁻¹ * y ^ n)⁻¹)) := by congr 1; group
      _ ≤ _ := map_mul_le_add l _ _
      _ = _ := by rw [map_inv_eq_map]
  have habs : C * B * ((n : ℝ) * l x) ≤ 1 / 2 := by
    have hb : (n : ℝ) * l x ≤ 1 / (2 * C * B) :=
      hx.le.trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * C * B)).mp hb
    nlinarith
  have hbound : (n : ℝ) * l z ≤ C * l ((x ^ n)⁻¹ * y ^ n) +
      (C * B * ((n : ℝ) * l x)) * ((n : ℝ) * l z) := by
    calc
      (n : ℝ) * l z ≤ C * l (z ^ n) := hl.escape z n hzpow
      _ ≤ C * (l ((x ^ n)⁻¹ * y ^ n) +
          B * ((n : ℝ) * l x) * ((n : ℝ) * l z)) := by
        exact mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right hprod _)) hC.le
      _ = _ := by ring
  have herr := mul_le_mul_of_nonneg_right habs
    (mul_nonneg (Nat.cast_nonneg n) (apply_nonneg l z))
  change (n : ℝ) * l z ≤ 2 * C * l ((x ^ n)⁻¹ * y ^ n)
  nlinarith

end Submission.Obl.hs304_exponential_local_homeomorph
