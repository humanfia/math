import Submission.Obl.k4_scalar_candidate_original_return.Defs

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open scoped ENNReal

/-- Multiplying the unchanged full-prior floor by the original prior's own
plank floor gives the numerical mass floor used by finite visibility. -/
lemma candidate_witness_mass_floor {N K Δ d s c σ : ℝ} (hN : 0 < N)
    (hK : 0 < K) (hΔ : 0 < Δ) (priorMass selectedMass : ENNReal)
    (hprior : ENNReal.ofReal (N ^ (-d * s) * Δ / K) ≤ priorMass)
    (hselected : ENNReal.ofReal (N ^ (-d * c - σ) * Δ) * priorMass ≤ selectedMass) :
    ENNReal.ofReal (N ^ (-d * (s + c) - σ) * Δ ^ 2 / K) ≤ selectedMass := by
  have hpow : N ^ (-d * c - σ) * N ^ (-d * s) = N ^ (-d * (s + c) - σ) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hprod : (N ^ (-d * c - σ) * Δ) * (N ^ (-d * s) * Δ / K) =
      N ^ (-d * (s + c) - σ) * Δ ^ 2 / K := by
    calc
      _ = (N ^ (-d * c - σ) * N ^ (-d * s)) * Δ ^ 2 / K := by ring
      _ = _ := by rw [hpow]
  calc
    _ = ENNReal.ofReal ((N ^ (-d * c - σ) * Δ) * (N ^ (-d * s) * Δ / K)) := by rw [hprod]
    _ = ENNReal.ofReal (N ^ (-d * c - σ) * Δ) * ENNReal.ofReal (N ^ (-d * s) * Δ / K) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (N ^ (-d * c - σ) * Δ) * priorMass :=
      mul_le_mul_of_nonneg_left hprior zero_le
    _ ≤ _ := hselected

/-- A candidate and the old graph are close in normalized units at every
assigned incidence, before any base-cell enlargement. -/
lemma candidate_residual_value_bound {N K s center c σ signal p f : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hc : 0 ≤ c) (hσc : σ ≤ c / 2)
    (hclose : |s - center| ≤ σ / 4)
    (hfit : |signal - p| ≤ N ^ (σ - center - c))
    (hold : |signal - f| ≤ K * N ^ (-s)) :
    |N ^ s * (p - f)| ≤ 2 * K := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hexp : s + (σ - center - c) ≤ 0 := by
    linarith only [(abs_le.mp hclose).2, hσc, hc]
  have hfirst : N ^ s * N ^ (σ - center - c) ≤ 1 := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN hexp
  have hsecond : N ^ s * (K * N ^ (-s)) = K := by
    rw [Real.rpow_neg hN0.le]
    have hpos := Real.rpow_pos_of_pos hN0 s
    field_simp
  have htriangle : |p - f| ≤ |signal - p| + |signal - f| := by
    calc
      _ = |(p - signal) + (signal - f)| := by ring_nf
      _ ≤ |p - signal| + |signal - f| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm p signal]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN0 s)]
  calc
    _ ≤ N ^ s * (N ^ (σ - center - c) + K * N ^ (-s)) :=
      mul_le_mul_of_nonneg_left (htriangle.trans (add_le_add hfit hold)) (by positivity)
    _ = N ^ s * N ^ (σ - center - c) + K := by rw [mul_add, hsecond]
    _ ≤ 1 + K := add_le_add hfirst le_rfl
    _ ≤ _ := by linarith only [hK]

end Submission.Obl.k4_scalar_candidate_original_return
