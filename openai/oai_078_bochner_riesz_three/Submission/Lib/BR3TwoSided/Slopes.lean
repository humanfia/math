/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/Slopes.lean`.
-/

import Submission.Lib.BR3TwoSided.Basic

namespace Submission.Lib.BR3TwoSided

/-- The elementary total slope count uses the bound on the entire line union,
and does not replace it by a bound for an individual pencil. -/
theorem bounded_slope_bins {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (S : Finset Plane) (hS : ∀ l ∈ S, |l 0| ≤ 1) :
    ((S.image (fun l => ⌊l 0 / ρ⌋)).card : ℝ) ≤ 4 * ρ ^ (-1 : ℝ) := by
  classical
  have hsub : S.image (fun l => ⌊l 0 / ρ⌋) ⊆
      Finset.Icc ⌊(-1 : ℝ) / ρ⌋ ⌊(1 : ℝ) / ρ⌋ := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hS l hl)
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right hlo hρ.le),
        Int.floor_mono (div_le_div_of_nonneg_right hhi hρ.le)⟩
  have hcard : ((S.image (fun l => ⌊l 0 / ρ⌋)).card : ℝ) ≤
      ((Finset.Icc ⌊(-1 : ℝ) / ρ⌋ ⌊(1 : ℝ) / ρ⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hcard.trans ?_
  calc
    _ ≤ (1 : ℝ) / ρ - (-1 : ℝ) / ρ + 2 :=
      Submission.Lib.BR3TwoSided.Packing.cast_card_Icc_floor_le
        (div_le_div_of_nonneg_right (by norm_num) hρ.le)
    _ ≤ 4 * ρ ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      apply (mul_le_mul_iff_left₀ hρ).mp
      field_simp
      nlinarith

theorem Configuration.slope_bin_bound {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (((P.biUnion T).image (fun l => ⌊l 0 / ρ⌋)).card : ℝ) ≤
      4 * ρ ^ (-1 : ℝ) := by
  apply bounded_slope_bins hρ hρ1
  intro l hl
  obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
  exact ((h.2.2.2.2.2 x hx).2.1 l hl).1

/-- For losses past the one-dimensional slope threshold, the conclusion is
already supplied by the exact bad configurations at a suitably small scale. -/
theorem smallSlopeWitness_of_one_lt {s d t ξ η D : ℝ}
    (h : ¬ FixedGain s d t) (hξ : 0 < ξ) (hη : 0 < η) (hD : 0 < D)
    (hlarge : 1 < s + ξ) : SmallSlopeWitness s d t ξ η D := by
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := s + ξ - 1) (C := 4) (by linarith) (by norm_num)
  obtain ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hLP, hLT, hbad⟩ :=
    exists_bad_configuration h hξ hη (lt_min hD hD₀)
  refine ⟨ρ, hρ, hρD.trans_le (min_le_left D D₀), hρ1,
    P, m, T, hC, hLP, hLT, hbad, ?_⟩
  calc
    _ ≤ 4 * ρ ^ (-1 : ℝ) := hC.slope_bin_bound hρ hρ1.le
    _ ≤ ρ ^ (-s - ξ) := by
      have hh := hsmall ρ hρ (hρD.trans_le (min_le_right D D₀))
      have hmul := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hρ.le (-s - ξ))
      calc
        4 * ρ ^ (-1 : ℝ) = (4 * ρ ^ (s + ξ - 1)) * ρ ^ (-s - ξ) := by
          rw [mul_assoc, ← Real.rpow_add hρ]
          congr 2
          ring
        _ ≤ _ := by simpa using hmul

end Submission.Lib.BR3TwoSided
