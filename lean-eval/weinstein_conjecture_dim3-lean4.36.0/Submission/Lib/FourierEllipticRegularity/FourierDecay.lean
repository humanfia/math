-- Adapted from: here:o018
import Mathlib

/-! # Absorbing the variable part of a frozen first-order symbol

A Fourier transform of a localized weak solution is initially only bounded.
Truncation of the polynomial frequency weight allows the convolution estimate
to improve its decay before finiteness of the stronger norm is known.
-/

noncomputable section
namespace Submission.Lib.FourierEllipticRegularity

open Set Filter Function MeasureTheory

variable {V : Type*} [NormedAddCommGroup V]

def freqWeight (ρ : ℝ) (n : ℕ) (ξ : V) : ℝ := (1 + ρ * ‖ξ‖) ^ n

theorem one_le_freqWeight {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) (ξ : V) : 1 ≤ freqWeight ρ n ξ :=
  one_le_pow₀ (by nlinarith [mul_nonneg hρ (norm_nonneg ξ)])

theorem freqWeight_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) (ξ η : V) :
    freqWeight ρ n ξ ≤ freqWeight ρ n η * freqWeight ρ n (ξ - η) := by
  rw [freqWeight, freqWeight, freqWeight, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hn := norm_add_le η (ξ - η)
  rw [add_sub_cancel] at hn
  nlinarith [mul_le_mul_of_nonneg_left hn hρ, mul_nonneg (mul_nonneg hρ (norm_nonneg η))
    (mul_nonneg hρ (norm_nonneg (ξ - η)))]

variable [MeasurableSpace V] {μ : Measure V}

/-- The kernel requires one small weighted L¹ norm. Its other norms, and the
size of the original bounded function, need not be small. -/
theorem weighted_convolution_absorb {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) {K f : V → ℝ}
    (hK₀ : ∀ η, 0 ≤ K η) (hf₀ : ∀ ξ, 0 ≤ f ξ) {C U : ℝ} (hC : 0 ≤ C) (hU : ∀ ξ, f ξ ≤ U)
    (hK : Integrable (fun η ↦ K η * freqWeight ρ n η) μ)
    (hsmall : (∫ η, K η * freqWeight ρ n η ∂μ) < 1)
    (hf : ∀ ξ, f ξ ≤ C / freqWeight ρ n ξ + ∫ η, K η * f (ξ-η) ∂μ) :
    ∀ ξ, freqWeight ρ n ξ * f ξ ≤ C / (1 - ∫ η, K η * freqWeight ρ n η ∂μ) := by
  let w := freqWeight (V := V) ρ n
  have hw (ξ : V) : 1 ≤ w ξ := one_le_freqWeight hρ n ξ
  suffices aux : ∀ N : ℝ, 1 ≤ N →
      (⨆ ξ, min (w ξ) N * f ξ) ≤ C / (1 - ∫ η, K η * w η ∂μ) by
    intro ξ
    have h := aux (w ξ) (hw ξ)
    have hb : BddAbove (range fun η ↦ min (w η) (w ξ) * f η) :=
      ⟨w ξ * U, forall_mem_range.mpr fun η ↦ mul_le_mul (min_le_right ..) (hU η) (hf₀ η) (by linarith [hw ξ])⟩
    exact (show w ξ * f ξ ≤ _ from by simpa using le_ciSup hb ξ).trans h
  intro N hN
  let t (ξ : V) := min (w ξ) N
  let m := ⨆ ξ, t ξ * f ξ
  have ht₀ ξ : 0 ≤ t ξ := le_min (by linarith [hw ξ]) (by linarith)
  have hb : BddAbove (range fun ξ ↦ t ξ * f ξ) :=
    ⟨N * U, forall_mem_range.mpr fun ξ ↦ mul_le_mul (min_le_right ..) (hU ξ) (hf₀ ξ) (by linarith)⟩
  have hm ξ : t ξ * f ξ ≤ m := le_ciSup hb ξ
  have ht (ξ η : V) : t ξ ≤ w η * t (ξ-η) := by
    rw [show w η * t (ξ-η) = min (w η * w (ξ-η)) (w η * N) from
      mul_min_of_nonneg _ _ (by linarith [hw η])]
    exact le_min ((min_le_left ..).trans (freqWeight_sub_le hρ n ξ η))
      ((min_le_right ..).trans (le_mul_of_one_le_left (by linarith) (hw η)))
  have hh (ξ : V) : t ξ * (∫ η, K η * f (ξ-η) ∂μ) ≤ (∫ η, K η * w η ∂μ) * m := by
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_mono_of_nonneg (Eventually.of_forall (fun η ↦ mul_nonneg (ht₀ ξ)
      (mul_nonneg (hK₀ η) (hf₀ _)))) (hK.mul_const m)
    filter_upwards with η
    calc
      t ξ * (K η * f (ξ-η)) ≤ (w η * t (ξ-η)) * (K η * f (ξ-η)) :=
        mul_le_mul_of_nonneg_right (ht ξ η) (mul_nonneg (hK₀ η) (hf₀ _))
      _ = K η * w η * (t (ξ-η) * f (ξ-η)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm _) (mul_nonneg (hK₀ η) (by linarith [hw η]))
  have haux (ξ : V) : t ξ * f ξ ≤ C + (∫ η, K η * w η ∂μ) * m := calc
    _ ≤ t ξ * (C / w ξ + ∫ η, K η * f (ξ-η) ∂μ) := by
      exact mul_le_mul_of_nonneg_left (hf ξ) (ht₀ ξ)
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add _ (hh ξ)
      calc
        _ ≤ w ξ * (C / w ξ) := mul_le_mul_of_nonneg_right (min_le_left ..) (div_nonneg hC (by linarith [hw ξ]))
        _ = _ := mul_div_cancel₀ _ (by linarith [hw ξ])
  have hsup : m ≤ C + (∫ η, K η * w η ∂μ) * m := ciSup_le haux
  have hden : 0 < 1 - ∫ η, K η * w η ∂μ := sub_pos.mpr hsmall
  exact (le_div_iff₀ hden).mpr (by linarith)

end Submission.Lib.FourierEllipticRegularity
