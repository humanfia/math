/-
Adapted from: here:o084
General prepared-cut precision estimates developed by session x0308.
-/
import Submission.Lib.BR3RootAlignment.TailAbsorption

namespace Submission.Lib.BR3PreparedPrecision

open scoped BigOperators

/-- A fixed positive cutoff power eventually gives a cutoff at least two. -/
theorem exists_tail_cutoff_threshold {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → 2 ≤ ε ^ (-τ) := by
  refine ⟨Real.exp (-(Real.log 2) / τ), Real.exp_pos _, ?_⟩
  intro ε he heps
  have hh := Real.log_lt_log he heps
  rw [Real.log_exp] at hh
  have hprod := (lt_div_iff₀ hτ).mp hh
  apply (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) (Real.rpow_pos_of_pos he _)).mp
  rw [Real.log_rpow he]
  nlinarith only [hprod]

/-- The scalar tail UPPER BOUND itself lies below the selected amplitude.
The order precedes its tail constant, and precision precedes all actual
energies, amplitudes, numerical alphabets and later cutoffs. The winner
comparison uses the literal original-to-selected16q² mass estimate. -/
theorem uniform_scalar_winner_tail_floor (K A τ M ω : ℝ)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hM : 0 < M) :
    ∃ k : ℕ, ∀ Ctail : ℝ, 0 ≤ Ctail → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 → ∀ (q : ℕ) (N E : ℝ) (y z : ℂ) (T : ℝ),
        (q : ℝ) ≤ M * ε ^ (-ω) → 0 ≤ N → 0 ≤ E → N ^ 2 ≤ K * E →
        ε ^ A * E ≤ ‖y‖ ^ 2 → ‖y‖ ^ 2 ≤ 16 * (q : ℝ) ^ 2 * ‖z‖ ^ 2 →
        ε ^ (-τ) ≤ T → 2 ≤ T ∧ 2 * Ctail * T ^ (-((k : ℝ) + 1)) * N ≤ ‖z‖ := by
  obtain ⟨k, hk⟩ := Submission.Lib.BR3RootAlignment.exists_root_tail_order (A := A + 2 * ω) hτ
  obtain ⟨εtwo, hεtwo, htwo⟩ := exists_tail_cutoff_threshold hτ
  refine ⟨k, ?_⟩
  intro Ctail hCtail
  let C := 64 * M ^ 2 * Ctail ^ 2 * K + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨εtail, hεtail, htail⟩ := hk C hC
  refine ⟨min εtail εtwo, lt_min hεtail hεtwo, ?_⟩
  intro ε he heps q N E y z T hq hN hE henergy hfloor hwin hT
  have heTail : ε < εtail := heps.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have heTwo : ε < εtwo := heps.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hTtwo : 2 ≤ T := (htwo ε he heTwo).trans hT
  let B := ε ^ (-τ)
  let D := Ctail * T ^ (-((k : ℝ) + 1)) * N
  have hB : 0 < B := Real.rpow_pos_of_pos he _
  have hTpos : 0 < T := hB.trans_le hT
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hden : 0 < B ^ (2 * (k + 1)) := by positivity
  have hsmall := htail ε he heTail
  have hconst : 64 * M ^ 2 * Ctail ^ 2 * K / B ^ (2 * (k + 1)) ≤ ε ^ (A + 2 * ω) := by
    apply (div_le_iff₀ hden).mpr
    have hn := (div_le_iff₀ hden).mp hsmall
    calc
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ ε ^ (A + 2 * ω) / 2 * B ^ (2 * (k + 1)) := hn
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.rpow_pos_of_pos he (A + 2 * ω)]) hden.le
  have hdecay : T ^ (-((k : ℝ) + 1)) ≤ 1 / B ^ (k + 1) := by
    have hm := Real.rpow_le_rpow_of_nonpos hB hT (neg_nonpos.mpr (by positivity : 0 ≤ (k : ℝ) + 1))
    have heq : B ^ (-((k : ℝ) + 1)) = 1 / B ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hB.le, Real.rpow_natCast]
      simp only [one_div]
    exact hm.trans_eq heq
  have hDsq : D ^ 2 ≤ (Ctail ^ 2 / B ^ (2 * (k + 1))) * (K * E) := by
    calc
      _ ≤ (Ctail * (1 / B ^ (k + 1)) * N) ^ 2 :=
        pow_le_pow_left₀ hD (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdecay hCtail) hN) 2
      _ = (Ctail ^ 2 / B ^ (2 * (k + 1))) * N ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, one_pow, ← pow_mul, Nat.mul_comm (k + 1) 2]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)
  have htailSquare : 64 * M ^ 2 * D ^ 2 ≤ ε ^ (A + 2 * ω) * E := by
    calc
      _ ≤ 64 * M ^ 2 * ((Ctail ^ 2 / B ^ (2 * (k + 1))) * (K * E)) :=
        mul_le_mul_of_nonneg_left hDsq (by positivity)
      _ = (64 * M ^ 2 * Ctail ^ 2 * K / B ^ (2 * (k + 1))) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst hE
  have hcancel : ε ^ (2 * ω) * (ε ^ (-ω)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
    norm_num only [Nat.cast_ofNat]
    rw [show 2 * ω + (-ω) * (2 : ℝ) = 0 by ring, Real.rpow_zero]
  have hfloorScaled : ε ^ (A + 2 * ω) * E ≤ 16 * M ^ 2 * ‖z‖ ^ 2 := by
    have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2
    calc
      _ = ε ^ (2 * ω) * (ε ^ A * E) := by rw [Real.rpow_add he]; ring
      _ ≤ ε ^ (2 * ω) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hfloor (Real.rpow_pos_of_pos he _).le
      _ ≤ ε ^ (2 * ω) * (16 * (q : ℝ) ^ 2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hwin (Real.rpow_pos_of_pos he _).le
      _ ≤ ε ^ (2 * ω) * (16 * (M * ε ^ (-ω)) ^ 2 * ‖z‖ ^ 2) := by gcongr
      _ = 16 * M ^ 2 * ‖z‖ ^ 2 := by
        rw [mul_pow]
        linear_combination (16 * M ^ 2 * ‖z‖ ^ 2) * hcancel
  have hsq : (16 * M ^ 2) * (4 * D ^ 2) ≤ (16 * M ^ 2) * ‖z‖ ^ 2 := by
    nlinarith only [htailSquare, hfloorScaled]
  have hsq' : 4 * D ^ 2 ≤ ‖z‖ ^ 2 := (mul_le_mul_iff_right₀ (by positivity : 0 < 16 * M ^ 2)).mp hsq
  refine ⟨hTtwo, ?_⟩
  have hh : 2 * D ≤ ‖z‖ := by nlinarith only [hsq', hD, norm_nonneg z]
  dsimp [D] at hh
  nlinarith only [hh]

end Submission.Lib.BR3PreparedPrecision
