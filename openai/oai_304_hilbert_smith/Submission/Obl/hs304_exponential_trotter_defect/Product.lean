import Mathlib

namespace Submission.Obl.hs304_exponential_trotter_defect

variable {G : Type*} [Group G]

lemma length_pow_le (l : GroupNorm G) (x : G) (n : ℕ) :
    l (x ^ n) ≤ (n : ℝ) * l x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      l (x ^ (n + 1)) ≤ l (x ^ n) + l x := by
        rw [pow_succ]
        exact map_mul_le_add l _ _
      _ ≤ (n : ℝ) * l x + l x := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * l x := by push_cast; ring

lemma length_commutator_le (l : GroupNorm G) (x y : G) :
    l (x * y * x⁻¹ * y⁻¹) ≤ 2 * (l x + l y) := by
  have h₁ := map_mul_le_add l x y
  have h₂ := map_mul_le_add l (x * y) x⁻¹
  have h₃ := map_mul_le_add l (x * y * x⁻¹) y⁻¹
  simp only [map_inv_eq_map] at h₂ h₃
  linarith

lemma length_conjugate_le (l : GroupNorm G) {R C : ℝ}
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {g x : G} (hg : l g < R) (hx : l x < R) :
    l (g * x * g⁻¹) ≤ (1 + C * l g) * l x := by
  have hid : g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
  calc
    l (g * x * g⁻¹) = l ((g * x * g⁻¹ * x⁻¹) * x) := congrArg l hid
    _ ≤ l (g * x * g⁻¹ * x⁻¹) + l x := map_mul_le_add l _ _
    _ ≤ C * l g * l x + l x := by linarith [hcomm g x hg hx]
    _ = (1 + C * l g) * l x := by ring

lemma product_power_defect_step (a b : G) (k : ℕ) :
    (a ^ (k + 1) * b ^ (k + 1))⁻¹ * (a * b) ^ (k + 1) =
      ((b ^ (k + 1))⁻¹ * ((a ^ k)⁻¹ * b * ((a ^ k)⁻¹)⁻¹ * b⁻¹) *
        ((b ^ (k + 1))⁻¹)⁻¹) *
      ((a ^ k * b ^ k)⁻¹ * (a * b) ^ k) := by
  rw [pow_succ' a k, pow_succ' (a * b) k]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [pow_succ' b k]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

/-- Comparing an alternating product with the corresponding blocked product costs a
uniform constant times the product of the total lengths of its two increments. -/
lemma product_power_defect (l : GroupNorm G) {R C S : ℝ} (hC : 0 ≤ C)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {a b : G} {n : ℕ} (hn : 0 < n)
    (ha : (n : ℝ) * l a ≤ S) (hb : (n : ℝ) * l b ≤ S)
    (hsmall : 4 * S < R) :
    l ((a ^ n * b ^ n)⁻¹ * (a * b) ^ n) ≤
      (1 + C * S) * C * ((n : ℝ) * l a) * ((n : ℝ) * l b) := by
  have hla : 0 ≤ l a := apply_nonneg l a
  have hlb : 0 ≤ l b := apply_nonneg l b
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hS : 0 ≤ S := (mul_nonneg hn0 hla).trans ha
  have hSR : S < R := by linarith
  have hpa (i : ℕ) (hi : i ≤ n) : l (a ^ i) ≤ (n : ℝ) * l a := by
    exact (length_pow_le l a i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hla)
  have hpb (i : ℕ) (hi : i ≤ n) : l (b ^ i) ≤ S := by
    exact (length_pow_le l b i).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hlb).trans hb)
  have hbS : l b ≤ S := by simpa using hpb 1 hn
  let q : ℝ := (1 + C * S) * C * ((n : ℝ) * l a) * l b
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hstep (i : ℕ) (hi : i + 1 ≤ n) :
      l ((b ^ (i + 1))⁻¹ * ((a ^ i)⁻¹ * b * ((a ^ i)⁻¹)⁻¹ * b⁻¹) *
        ((b ^ (i + 1))⁻¹)⁻¹) ≤ q := by
    have hin : i ≤ n := by omega
    have hai : l ((a ^ i)⁻¹) ≤ (n : ℝ) * l a := by
      simpa only [map_inv_eq_map] using hpa i hin
    have haiS : l ((a ^ i)⁻¹) ≤ S := hai.trans ha
    have hbiS : l ((b ^ (i + 1))⁻¹) ≤ S := by
      simpa only [map_inv_eq_map] using hpb (i + 1) hi
    let z : G := (a ^ i)⁻¹ * b * ((a ^ i)⁻¹)⁻¹ * b⁻¹
    have hzR : l z < R := by
      calc
        l z ≤ 2 * (l ((a ^ i)⁻¹) + l b) := length_commutator_le l _ _
        _ ≤ 4 * S := by linarith
        _ < R := hsmall
    have hz : l z ≤ C * ((n : ℝ) * l a) * l b := by
      calc
        l z ≤ C * l ((a ^ i)⁻¹) * l b :=
          hcomm _ _ (haiS.trans_lt hSR) (hbS.trans_lt hSR)
        _ ≤ C * ((n : ℝ) * l a) * l b := by gcongr
    calc
      l ((b ^ (i + 1))⁻¹ * z * ((b ^ (i + 1))⁻¹)⁻¹) ≤
          (1 + C * l ((b ^ (i + 1))⁻¹)) * l z :=
        length_conjugate_le l hcomm (hbiS.trans_lt hSR) hzR
      _ ≤ (1 + C * S) * (C * ((n : ℝ) * l a) * l b) := by
        gcongr
      _ = q := by dsimp [q]; ring
  have hbound (i : ℕ) : i ≤ n →
      l ((a ^ i * b ^ i)⁻¹ * (a * b) ^ i) ≤ (i : ℝ) * q := by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [product_power_defect_step]
      have hmul := map_mul_le_add l
        ((b ^ (i + 1))⁻¹ * ((a ^ i)⁻¹ * b * ((a ^ i)⁻¹)⁻¹ * b⁻¹) *
          ((b ^ (i + 1))⁻¹)⁻¹)
        ((a ^ i * b ^ i)⁻¹ * (a * b) ^ i)
      have hs := hstep i hi
      push_cast
      linarith
  calc
    l ((a ^ n * b ^ n)⁻¹ * (a * b) ^ n) ≤ (n : ℝ) * q := hbound n le_rfl
    _ = (1 + C * S) * C * ((n : ℝ) * l a) * ((n : ℝ) * l b) := by
      dsimp [q]
      ring

end Submission.Obl.hs304_exponential_trotter_defect
