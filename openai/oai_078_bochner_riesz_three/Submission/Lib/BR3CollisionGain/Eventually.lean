import Mathlib

/-!
# Small-scale eventualities

Own code of session x0514 (o141). Elementary facts as `ρ → 0⁺`: negative powers exceed
every constant, and polylogarithmic factors are below every negative power.
-/

namespace Submission.Lib.BR3CollisionGain

open Filter Topology

theorem eventually_pos_nhdsGT : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ :=
  eventually_nhdsWithin_of_forall (fun _ h => h)

theorem eventually_lt_nhdsGT {D : ℝ} (hD : 0 < D) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < D :=
  eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hD)

theorem eventually_le_rpow_neg (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), M ≤ ρ ^ (-κ) := by
  have h1 : Tendsto (fun ρ : ℝ => ρ⁻¹ ^ κ) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_inv_nhdsGT_zero
  filter_upwards [h1.eventually (eventually_ge_atTop M), eventually_pos_nhdsGT] with ρ hρ hpos
  rwa [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]

/-- Polylogarithmic factors are below every negative power at small scales. -/
theorem eventually_log_pow_le (C a b : ℝ) (k : ℕ) {κ : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * (a + b * Real.log ρ⁻¹) ^ k ≤ ρ ^ (-κ) := by
  set ε : ℝ := κ / (2 * (k + 1)) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεk : ε * k ≤ κ / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  filter_upwards [eventually_le_rpow_neg (|C| * (a + b / ε) ^ k) (by linarith : 0 < κ / 2),
    eventually_pos_nhdsGT, eventually_lt_nhdsGT one_pos] with ρ hM hpos hρ1
  have hinv1 : 1 ≤ ρ⁻¹ := one_le_inv_iff₀.mpr ⟨hpos, hρ1.le⟩
  have hlog0 : 0 ≤ Real.log ρ⁻¹ := Real.log_nonneg hinv1
  have hlog : Real.log ρ⁻¹ ≤ ρ⁻¹ ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
  have hpe : 1 ≤ ρ⁻¹ ^ ε := Real.one_le_rpow hinv1 hε.le
  have hX0 : 0 ≤ a + b * Real.log ρ⁻¹ := by positivity
  have hX : a + b * Real.log ρ⁻¹ ≤ (a + b / ε) * ρ⁻¹ ^ ε := by
    have h1 : b * Real.log ρ⁻¹ ≤ b * (ρ⁻¹ ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hb
    have h2 : a ≤ a * ρ⁻¹ ^ ε := le_mul_of_one_le_right ha hpe
    have h3 : b * (ρ⁻¹ ^ ε / ε) = b / ε * ρ⁻¹ ^ ε := by ring
    nlinarith
  have hXk : (a + b * Real.log ρ⁻¹) ^ k ≤ (a + b / ε) ^ k * ρ⁻¹ ^ (κ / 2) := by
    calc (a + b * Real.log ρ⁻¹) ^ k ≤ ((a + b / ε) * ρ⁻¹ ^ ε) ^ k := pow_le_pow_left₀ hX0 hX k
      _ = (a + b / ε) ^ k * ρ⁻¹ ^ (ε * k) := by
          rw [mul_pow, ← Real.rpow_natCast (ρ⁻¹ ^ ε), ← Real.rpow_mul (by positivity)]
      _ ≤ (a + b / ε) ^ k * ρ⁻¹ ^ (κ / 2) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hinv1 hεk)
          positivity
  have hneg : ρ ^ (-κ) = ρ⁻¹ ^ (κ / 2) * ρ⁻¹ ^ (κ / 2) := by
    rw [← Real.rpow_add (by positivity), add_halves, Real.rpow_neg hpos.le,
      Real.inv_rpow hpos.le]
  have hM' : |C| * (a + b / ε) ^ k ≤ ρ⁻¹ ^ (κ / 2) := by
    rwa [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le] at hM
  have hp0 : 0 ≤ ρ⁻¹ ^ (κ / 2) := by positivity
  calc C * (a + b * Real.log ρ⁻¹) ^ k ≤ |C| * (a + b * Real.log ρ⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((a + b / ε) ^ k * ρ⁻¹ ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_left hXk (abs_nonneg C)
    _ = (|C| * (a + b / ε) ^ k) * ρ⁻¹ ^ (κ / 2) := by ring
    _ ≤ ρ⁻¹ ^ (κ / 2) * ρ⁻¹ ^ (κ / 2) := mul_le_mul_of_nonneg_right hM' hp0
    _ = ρ ^ (-κ) := hneg.symm

/-- Extract a scale threshold from an eventuality at `0⁺`. -/
theorem exists_threshold {p : ℝ → Prop} (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), p ρ) :
    ∃ D > 0, ∀ ρ, 0 < ρ → ρ < D → p ρ := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hp⟩ := h
  refine ⟨ε, hε, fun ρ hρ hρε => hp ?_ hρ⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
  exact hρε

/-- The top dyadic level below `ρ^β / Δ`. -/
theorem dyadic_top {X : ℝ} (hX : 1 ≤ X) :
    (2 : ℝ) ^ (⌊Real.logb 2 X⌋₊) ≤ X ∧ X < (2 : ℝ) ^ (⌊Real.logb 2 X⌋₊ + 1) := by
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX
  have hl0 : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  constructor
  · have h1 : ((⌊Real.logb 2 X⌋₊ : ℕ) : ℝ) ≤ Real.logb 2 X := Nat.floor_le hl0
    calc (2 : ℝ) ^ (⌊Real.logb 2 X⌋₊) = (2 : ℝ) ^ ((⌊Real.logb 2 X⌋₊ : ℕ) : ℝ) :=
          (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 X) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = X := Real.rpow_logb (by norm_num) (by norm_num) hX0
  · have h1 : Real.logb 2 X < ((⌊Real.logb 2 X⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    calc X = (2 : ℝ) ^ (Real.logb 2 X) := (Real.rpow_logb (by norm_num) (by norm_num) hX0).symm
      _ < (2 : ℝ) ^ ((⌊Real.logb 2 X⌋₊ + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      _ = (2 : ℝ) ^ (⌊Real.logb 2 X⌋₊ + 1) := Real.rpow_natCast 2 _

/-- The logarithmic size parameter. -/
theorem log_size {ρ c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c) :
    (2 : ℝ) ^ 15 * ρ ^ (-c) ≤ (2 : ℝ) ^ (⌈c * Real.logb 2 ρ⁻¹ + 15⌉₊) ∧
      ((⌈c * Real.logb 2 ρ⁻¹ + 15⌉₊ : ℕ) : ℝ) ≤ 16 + c / Real.log 2 * Real.log ρ⁻¹ := by
  have hinv : 1 < ρ⁻¹ := one_lt_inv_iff₀.mpr ⟨hρ, hρ1⟩
  have hl0 : 0 ≤ Real.logb 2 ρ⁻¹ := Real.logb_nonneg (by norm_num) hinv.le
  have hx0 : 0 ≤ c * Real.logb 2 ρ⁻¹ + 15 := by positivity
  constructor
  · have h1 : c * Real.logb 2 ρ⁻¹ + 15 ≤ ((⌈c * Real.logb 2 ρ⁻¹ + 15⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    calc (2 : ℝ) ^ 15 * ρ ^ (-c) = (2 : ℝ) ^ (c * Real.logb 2 ρ⁻¹ + 15) := by
          rw [Real.rpow_add (by norm_num), mul_comm c, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
            Real.rpow_neg hρ.le, Real.inv_rpow hρ.le]
          norm_num
          ring
      _ ≤ (2 : ℝ) ^ (((⌈c * Real.logb 2 ρ⁻¹ + 15⌉₊ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = (2 : ℝ) ^ (⌈c * Real.logb 2 ρ⁻¹ + 15⌉₊) := Real.rpow_natCast 2 _
  · have h1 := Nat.ceil_lt_add_one hx0
    have h3 : c * Real.logb 2 ρ⁻¹ = c / Real.log 2 * Real.log ρ⁻¹ := by
      rw [show Real.logb 2 ρ⁻¹ = Real.log ρ⁻¹ / Real.log 2 from rfl]; ring
    linarith

/-- Floor bounds for the zoom fibre size. -/
theorem floor_bounds {x : ℝ} (hx : 18 ≤ x) :
    9 ≤ ⌊x⌋₊ ∧ x / 18 ≤ ((⌊x⌋₊ / 9 : ℕ) : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : x - 1 < (⌊x⌋₊ : ℝ) := by have := Nat.lt_floor_add_one x; linarith
  have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have h9 : 9 ≤ ⌊x⌋₊ := by
    have : (9 : ℝ) ≤ ⌊x⌋₊ := by linarith
    exact_mod_cast this
  refine ⟨h9, ?_, h2⟩
  have h3 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ 9 * ((⌊x⌋₊ / 9 : ℕ) : ℝ) + 8 := by
    have := Nat.lt_div_mul_add (a := ⌊x⌋₊) (b := 9) (by norm_num)
    have h' : ⌊x⌋₊ ≤ 9 * (⌊x⌋₊ / 9) + 8 := by omega
    exact_mod_cast h'
  linarith

/-- Half rows. -/
theorem half_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < m / 2 ∧ ((m / 2 : ℕ) : ℝ) ≤ m / 2 ∧ (m : ℝ) / 3 ≤ ((m / 2 : ℕ) : ℝ) := by
  refine ⟨by omega, ?_, ?_⟩
  · have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    linarith
  · have : m ≤ 2 * (m / 2) + 1 := by omega
    have h' : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
      have : 1 ≤ m / 2 := by omega
      exact_mod_cast this
    linarith

end Submission.Lib.BR3CollisionGain
