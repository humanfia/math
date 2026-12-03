import Mathlib

/-! Canonical amplitude buckets. Each amplitude is fixed before the
intercept class; neither a coefficient bound nor a maximum bucket is used. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

noncomputable section

def amplitudeIndex (amplitude δ : ℝ) : ℕ :=
  Classical.choose (exists_nat_pow_near (le_max_left 1 (amplitude / δ)) (by norm_num : (1 : ℝ) < 2))

theorem amplitudeIndex_spec (amplitude δ : ℝ) :
    (2 : ℝ) ^ amplitudeIndex amplitude δ ≤ max 1 (amplitude / δ) ∧
      max 1 (amplitude / δ) < (2 : ℝ) ^ (amplitudeIndex amplitude δ + 1) :=
  Classical.choose_spec (exists_nat_pow_near (le_max_left 1 (amplitude / δ)) (by norm_num : (1 : ℝ) < 2))

theorem amplitudeIndex_upper (amplitude : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    amplitude ≤ δ * (2 : ℝ) ^ (amplitudeIndex amplitude δ + 1) := by
  have hh := (le_max_right 1 (amplitude / δ)).trans (amplitudeIndex_spec amplitude δ).2.le
  exact (div_le_iff₀ hδ).mp hh |>.trans_eq (mul_comm _ _)

theorem amplitudeIndex_lower {amplitude δ : ℝ} (hδ : 0 < δ)
    (hindex : amplitudeIndex amplitude δ ≠ 0) :
    δ * (2 : ℝ) ^ amplitudeIndex amplitude δ ≤ amplitude := by
  have hi : 1 ≤ amplitudeIndex amplitude δ := Nat.one_le_iff_ne_zero.mpr hindex
  have hp : (1 : ℝ) < 2 ^ amplitudeIndex amplitude δ := by
    calc
      _ < (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hi
  have hs := (amplitudeIndex_spec amplitude δ).1
  have hlarge : 1 < amplitude / δ := by
    by_contra h
    rw [max_eq_left (le_of_not_gt h)] at hs
    exact hp.not_ge hs
  rw [max_eq_right hlarge.le] at hs
  simpa only [mul_comm] using (le_div_iff₀ hδ).mp hs

def amplitudeExponent (N base : ℝ) (n : ℕ) : ℝ :=
  base + (n : ℝ) * Real.logb N 2

theorem amplitudeExponent_nonneg {N base : ℝ} (hN : 1 < N) (hbase : 0 ≤ base) (n : ℕ) :
    0 ≤ amplitudeExponent N base n := by
  have hh : 0 < Real.logb N 2 := Real.logb_pos hN (by norm_num)
  unfold amplitudeExponent
  positivity

theorem pow_amplitudeExponent {N : ℝ} (hN : 1 < N) (base : ℝ) (n : ℕ) :
    N ^ amplitudeExponent N base n = N ^ base * (2 : ℝ) ^ n := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  rw [amplitudeExponent, Real.rpow_add hN0]
  congr 1
  rw [mul_comm (n : ℝ), Real.rpow_mul hN0.le, Real.rpow_logb hN0 (ne_of_gt hN) (by norm_num),
    Real.rpow_natCast]

/-- The SAME bucket count used by the window upper bound also gives the
true retained partial lower bound, apart from the harmless zero bucket. -/
theorem amplitude_bucket_cutoff {N base amplitude δ A : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (hA : 0 < A)
    (hindex : amplitudeIndex amplitude δ ≠ 0) :
    δ * N ^ amplitudeExponent N base (amplitudeIndex amplitude δ) / (A * N ^ base) ≤
      amplitude / A := by
  rw [pow_amplitudeExponent hN]
  have hpow : 0 < N ^ base := Real.rpow_pos_of_pos (zero_lt_one.trans hN) _
  have heq : δ * (N ^ base * (2 : ℝ) ^ amplitudeIndex amplitude δ) / (A * N ^ base) =
      (δ * (2 : ℝ) ^ amplitudeIndex amplitude δ) / A := by field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right (amplitudeIndex_lower hδ hindex) hA.le

theorem amplitude_bucket_window {N base amplitude δ C : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (hC : 0 ≤ C) (hbudget : 2 * C ≤ N ^ base) :
    C * δ * max 1 (amplitude / δ) ≤
      δ * N ^ amplitudeExponent N base (amplitudeIndex amplitude δ) := by
  rw [pow_amplitudeExponent hN]
  have hupper := (amplitudeIndex_spec amplitude δ).2.le
  rw [pow_succ] at hupper
  calc
    _ ≤ C * δ * ((2 : ℝ) ^ amplitudeIndex amplitude δ * 2) :=
      mul_le_mul_of_nonneg_left hupper (mul_nonneg hC hδ.le)
    _ = δ * ((2 * C) * (2 : ℝ) ^ amplitudeIndex amplitude δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbudget (by positivity)) hδ.le

theorem amplitude_decay_geometric {N : ℝ} (hN : 1 < N)
    (base θ : ℝ) (n : ℕ) :
    N ^ (-θ * amplitudeExponent N base n) = N ^ (-θ * base) * ((2 : ℝ) ^ (-θ)) ^ n := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hexp : -θ * amplitudeExponent N base n =
      -θ * base + Real.logb N 2 * ((-θ) * (n : ℝ)) := by unfold amplitudeExponent; ring
  rw [hexp, Real.rpow_add hN0]
  congr 1
  rw [Real.rpow_mul hN0.le (Real.logb N 2) ((-θ) * (n : ℝ)),
    Real.rpow_logb hN0 (ne_of_gt hN) (by norm_num),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-θ) (n : ℝ), Real.rpow_natCast]

theorem amplitude_decay_ratio_lt_one {θ : ℝ} (hθ : 0 < θ) :
    0 ≤ (2 : ℝ) ^ (-θ) ∧ (2 : ℝ) ^ (-θ) < 1 := by
  exact ⟨Real.rpow_nonneg (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

theorem amplitude_decay_power_le {N base θ : ℝ} (hN : 1 < N)
    (hbase : 0 ≤ base) (hθ : 0 ≤ θ) (err a : ℝ) (n : ℕ) :
    N ^ (err - θ * a - θ * amplitudeExponent N base n) ≤
      N ^ (err - θ * a) * ((2 : ℝ) ^ (-θ)) ^ n := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  rw [show err - θ * a - θ * amplitudeExponent N base n =
      (err - θ * a) + (-θ * amplitudeExponent N base n) by ring,
    Real.rpow_add hN0, amplitude_decay_geometric hN]
  have hp : N ^ (-θ * base) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN.le (by nlinarith)
  have hh := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ((2 : ℝ) ^ (-θ)) ^ n)
  simpa only [one_mul] using mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ N ^ (err - θ * a))

def amplitudePacketMenu {ι : Type*} [DecidableEq ι]
    (Q : Finset ι) (amplitude : ι → ℝ) (δ : ℝ) (n : ℕ) : Finset ι := by
  classical
  exact Q.filter (fun b => amplitudeIndex (amplitude b) δ = n)

def amplitudeBucketSet {X ι : Type*} [DecidableEq ι]
    (Q : Finset ι) (parts : ι → Set X) (amplitude : ι → ℝ) (δ : ℝ) (n : ℕ) : Set X :=
  ⋃ b ∈ amplitudePacketMenu Q amplitude δ n, parts b

theorem measurableSet_amplitudeBucketSet {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    (Q : Finset ι) (parts : ι → Set X) (hparts : ∀ b ∈ Q, MeasurableSet (parts b))
    (amplitude : ι → ℝ) (δ : ℝ) (n : ℕ) :
    MeasurableSet (amplitudeBucketSet Q parts amplitude δ n) := by
  classical
  exact MeasurableSet.biUnion (amplitudePacketMenu Q amplitude δ n).countable_toSet
    (fun b hb => hparts b (Finset.mem_filter.mp hb).1)

theorem amplitudeBucketSet_cover {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    (μ : Measure X) (Q : Finset ι) (parts : ι → Set X) (amplitude : ι → ℝ) (δ : ℝ)
    (hcover : ∀ᵐ z ∂μ, ∃ b ∈ Q, z ∈ parts b) :
    ∀ᵐ z ∂μ, ∃ n, z ∈ amplitudeBucketSet Q parts amplitude δ n := by
  classical
  filter_upwards [hcover] with z hz
  obtain ⟨b, hb, hzb⟩ := hz
  exact ⟨amplitudeIndex (amplitude b) δ,
    mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩, hzb⟩⟩

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
