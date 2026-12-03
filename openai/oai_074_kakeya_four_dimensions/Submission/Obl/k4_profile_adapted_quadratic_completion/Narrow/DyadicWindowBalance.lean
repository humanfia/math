import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.WindowBalance

/-! A summable version of the window/light/slab balance. It avoids any
coefficient-dependent bound on the number of amplitude buckets. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal

theorem window_light_slab_decay {N d a γ : ℝ} (hN : 1 ≤ N)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    min (N ^ (d * γ) * N ^ (-a)) (N ^ (d * γ) * N ^ (-γ)) ≤
      N ^ (-((1 - d) * a / 2)) * N ^ (-((1 - d) * γ / 2)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  conv_rhs => rw [← Real.rpow_add hN0]
  by_cases hγ : γ ≤ a
  · apply (min_le_left _ _).trans
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + d) (sub_nonneg.mpr hγ)]
  · apply (min_le_right _ _).trans
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - d) (sub_nonneg.mpr (le_of_not_ge hγ))]

/-- Finite actual band counts and the two mass routes. The slab route is
needed only above the lightness transition, so zero gradients are harmless. -/
theorem mass_decay_from_count_routes {N d a γ err K C : ℝ}
    (hN : 1 ≤ N) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (mass V : ENNReal) (count : ℕ) (hcount : (count : ℝ) ≤ K * N ^ (d * γ + err))
    (hlight : mass ≤ (count : ENNReal) * V * ENNReal.ofReal (C * N ^ (-a)))
    (hslab : a < γ → mass ≤ (count : ENNReal) * V * ENNReal.ofReal (C * N ^ (-γ))) :
    mass ≤ V * ENNReal.ofReal (K * C *
      N ^ (err - (1 - d) * a / 2 - (1 - d) * γ / 2)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hc : (count : ENNReal) ≤ ENNReal.ofReal (K * N ^ (d * γ + err)) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcount
  have route (b : ℝ)
      (hb : mass ≤ (count : ENNReal) * V * ENNReal.ofReal (C * N ^ b)) :
      mass ≤ V * ENNReal.ofReal (K * C * N ^ (d * γ + err + b)) := by
    calc
      _ ≤ ENNReal.ofReal (K * N ^ (d * γ + err)) * V * ENNReal.ofReal (C * N ^ b) :=
        hb.trans (mul_le_mul' (mul_le_mul' hc le_rfl) le_rfl)
      _ = V * ENNReal.ofReal ((K * N ^ (d * γ + err)) * (C * N ^ b)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * N ^ (d * γ + err))]
        ring
      _ = _ := by
        congr 2
        simp only [Real.rpow_add hN0]
        ring
  by_cases hγ : γ ≤ a
  · apply (route (-a) hlight).trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hC)
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + d) (sub_nonneg.mpr hγ)]
  · apply (route (-γ) (hslab (lt_of_not_ge hγ))).trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hC)
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - d) (sub_nonneg.mpr (le_of_not_ge hγ))]

/-- Ordinary geometric summation for arbitrary measurable amplitude
pieces. The measure may carry all class and source weights already. -/
theorem mass_of_geometric_buckets {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (bucket : ℕ → Set X)
    (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ bucket n)
    {C ratio : ℝ} (hC : 0 ≤ C) (hratio : 0 ≤ ratio) (hratio1 : ratio < 1)
    (hmass : ∀ n, μ (bucket n) ≤ ENNReal.ofReal (C * ratio ^ n)) :
    μ univ ≤ ENNReal.ofReal (C / (1 - ratio)) := by
  have hcover' : μ univ = μ (⋃ n, bucket n) := by
    apply measure_congr
    filter_upwards [hcover] with x hx
    exact propext (iff_true_intro (mem_iUnion.mpr hx)).symm
  calc
    _ = μ (⋃ n, bucket n) := hcover'
    _ ≤ ∑' n, μ (bucket n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (C * ratio ^ n) := ENNReal.tsum_le_tsum hmass
    _ = ENNReal.ofReal (∑' n : ℕ, C * ratio ^ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hratio n))
        ((summable_geometric_of_lt_one hratio hratio1).mul_left C)).symm
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hratio hratio1, div_eq_mul_inv]

/-- Keep a common old-class density factor outside the entire amplitude
sum. No division by its selected mass is involved. -/
theorem mass_of_weighted_geometric_buckets {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (bucket : ℕ → Set X)
    (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ bucket n)
    (V : ENNReal) {C ratio : ℝ} (hC : 0 ≤ C) (hratio : 0 ≤ ratio) (hratio1 : ratio < 1)
    (hmass : ∀ n, μ (bucket n) ≤ V * ENNReal.ofReal (C * ratio ^ n)) :
    μ univ ≤ V * ENNReal.ofReal (C / (1 - ratio)) := by
  have hcover' : μ univ = μ (⋃ n, bucket n) := by
    apply measure_congr
    filter_upwards [hcover] with x hx
    exact propext (iff_true_intro (mem_iUnion.mpr hx)).symm
  calc
    _ = μ (⋃ n, bucket n) := hcover'
    _ ≤ ∑' n, μ (bucket n) := measure_iUnion_le _
    _ ≤ ∑' n, V * ENNReal.ofReal (C * ratio ^ n) := ENNReal.tsum_le_tsum hmass
    _ = V * ∑' n, ENNReal.ofReal (C * ratio ^ n) := ENNReal.tsum_mul_left
    _ = V * ENNReal.ofReal (∑' n : ℕ, C * ratio ^ n) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hratio n))
        ((summable_geometric_of_lt_one hratio hratio1).mul_left C)]
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hratio hratio1, div_eq_mul_inv]

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
