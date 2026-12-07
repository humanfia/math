import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.RadiusCost
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedSlicePrecision

/-!
# The scalar precision of a chain step

One precision `ε₀`, chosen after the fixed constants of the step (the parameter `ν`, the duration
`h`, the radius `R'`, the truncation exponent `θ ≤ ν/6`, the fiber and coherence constants, the
native width `Cn`, the output tolerance, the key and retention constants and the prepared tag
alphabet) and before every system, gives all the scalar absorptions of the step:
the alignment cost `log 2 + 3 log (2n+1) + (3/2)(log 4 + log Fiber) ≤ ν ℓ`, the coherent error
`3 log (2n+1) + ν ℓ + log 13 + (3/2)(log 4 + log Ca) ≤ 3ν ℓ`, the count capacity
`log (256 Cn + 7) ≤ h ℓ`, `log 2 ≤ min (ν, outTol) ℓ`, the prepared tag alphabet
`log q ≤ ν ℓ`, `q ≤ ε^-ν ≤ ε^-1`, and `2Cs + 2 ≤ ε^-ν`, `Kc ≤ ε^-ν`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

/-- A fixed constant is below `ε^-ν` for all small `ε`. -/
theorem exists_le_rpow_neg (c : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → c ≤ ε ^ (-ν) := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_const_le_log (c := Real.log (max c 1)) hν
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  have h1 := H ε hε hεε
  have h2 : Real.log (max c 1) ≤ Real.log (ε ^ (-ν)) := by
    rw [log_rpow_neg_eq hε]
    linarith
  have hpos : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h3 : max c 1 ≤ ε ^ (-ν) :=
    (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hε _)).mp h2
  exact (le_max_left _ _).trans h3

/-- A key count `⌈Cs ε^-a⌉` with `a ≤ 2ν` is at most `ε^-3ν` once `2Cs + 2 ≤ ε^-ν`. -/
theorem ceil_le_rpow_three {ε Cs a ν : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hCs : 0 ≤ Cs)
    (ha : 0 ≤ a) (haν : a ≤ 2 * ν) (hc : 2 * Cs + 2 ≤ ε ^ (-ν)) :
    (⌈Cs * ε ^ (-a)⌉₊ : ℝ) ≤ ε ^ (-(3 * ν)) := by
  have hEa : 1 ≤ ε ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
  have hceil : (⌈Cs * ε ^ (-a)⌉₊ : ℝ) ≤ Cs * ε ^ (-a) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h2a : ε ^ (-a) ≤ ε ^ (-(2 * ν)) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hsplit : ε ^ (-(3 * ν)) = ε ^ (-ν) * ε ^ (-(2 * ν)) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  rw [hsplit]
  have hE2 : 0 ≤ ε ^ (-(2 * ν)) := Real.rpow_nonneg hε.le _
  calc (⌈Cs * ε ^ (-a)⌉₊ : ℝ) ≤ Cs * ε ^ (-a) + 1 := hceil
    _ ≤ (Cs + 1) * ε ^ (-a) := by nlinarith
    _ ≤ (Cs + 1) * ε ^ (-(2 * ν)) := mul_le_mul_of_nonneg_left h2a (by linarith)
    _ ≤ ε ^ (-ν) * ε ^ (-(2 * ν)) := mul_le_mul_of_nonneg_right (by linarith) hE2

/-- **The scalar precision of a chain step.** -/
theorem exists_step_precision {ν h R' θ Fiber Ca Cn outTol Cs Kc : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hh : 0 < h) (hR' : 0 ≤ R') (hθ : 0 ≤ θ) (hθν : 6 * θ ≤ ν)
    (houtTol : 0 < outTol)
    (B' : ClassBounds) (hB' : B'.Valid) (C Q : ℝ) (hC : 0 < C) (hQ : 0 ≤ Q) (nm ng : ℕ)
    (hnm : 0 < nm) (hng : 0 < ng) (A : Type*) [Fintype A] [Nonempty A] :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Real.log 2 + 3 * Real.log (2 * LocalStrip.radiusCount ε θ R' + 1 : ℕ) +
          (3 / 2 : ℝ) * (Real.log 4 + Real.log Fiber) ≤ ν * Real.log (1 / ε) ∧
      3 * Real.log (2 * LocalStrip.radiusCount ε θ R' + 1 : ℕ) + ν * Real.log (1 / ε) +
          Real.log 13 + (3 / 2 : ℝ) * (Real.log 4 + Real.log Ca) ≤
        3 * ν * Real.log (1 / ε) ∧
      Real.log (256 * Cn + 7) ≤ h * Real.log (1 / ε) ∧
      Real.log 2 ≤ ν * Real.log (1 / ε) ∧ Real.log 2 ≤ outTol * Real.log (1 / ε) ∧
      Real.log (Fintype.card (FiniteCut.PreparedSliceTag nm ng
        ⌊max C 1 * ε ^ (-(Q * B'.Hhi))⌋₊ A) : ℝ) ≤ ν * Real.log (1 / ε) ∧
      (Fintype.card (FiniteCut.PreparedSliceTag nm ng
        ⌊max C 1 * ε ^ (-(Q * B'.Hhi))⌋₊ A) : ℝ) ≤ ε ^ (-ν) ∧
      (Fintype.card (FiniteCut.PreparedSliceTag nm ng
        ⌊max C 1 * ε ^ (-(Q * B'.Hhi))⌋₊ A) : ℝ) ≤ ε ^ (-(1 : ℝ)) ∧
      2 * Cs + 2 ≤ ε ^ (-ν) ∧ Kc ≤ ε ^ (-ν) := by
  have hν2 : 0 < ν / 2 := by positivity
  obtain ⟨ε1, hε1, H1⟩ := LocalStrip.exists_radius_cost_precision hR' hν2
    (Real.log 2 + (3 / 2 : ℝ) * (Real.log 4 + Real.log Fiber))
  obtain ⟨ε2, hε2, H2⟩ := LocalStrip.exists_radius_cost_precision hR' hν2
    (Real.log 13 + (3 / 2 : ℝ) * (Real.log 4 + Real.log Ca))
  obtain ⟨ε3, hε3, H3⟩ := exists_const_le_log (c := Real.log (256 * Cn + 7)) hh
  obtain ⟨ε4, hε4, H4⟩ := exists_const_le_log (c := Real.log 2) hν
  obtain ⟨ε5, hε5, H5⟩ := exists_const_le_log (c := Real.log 2) houtTol
  obtain ⟨ε6, hε6, H6⟩ := Cut.uniform_prepared_slice_tag_precision B' hB' C Q hC hQ nm ng hnm hng A hν
  obtain ⟨ε7, hε7, H7⟩ := exists_le_rpow_neg (2 * Cs + 2) hν
  obtain ⟨ε8, hε8, H8⟩ := exists_le_rpow_neg Kc hν
  refine ⟨min (min (min ε1 ε2) (min ε3 ε4)) (min (min ε5 ε6) (min (min ε7 ε8) 1)),
    by positivity, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
    fun ε hε hεε => ?_⟩
  have hεa : ε < min (min ε1 ε2) (min ε3 ε4) := hεε.trans_le (min_le_left _ _)
  have hεb : ε < min (min ε5 ε6) (min (min ε7 ε8) 1) := hεε.trans_le (min_le_right _ _)
  have he1 : ε < ε1 := hεa.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he2 : ε < ε2 := hεa.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have he3 : ε < ε3 := hεa.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he4 : ε < ε4 := hεa.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have he5 : ε < ε5 := hεb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he6 : ε < ε6 := hεb.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have he7 : ε < ε7 := hεb.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have he8 : ε < ε8 := hεb.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hel : ε < 1 := hεb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hℓ : 0 < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have := Real.log_neg hε hel
    linarith
  have hθℓ : 3 * θ * Real.log (1 / ε) ≤ ν / 2 * Real.log (1 / ε) :=
    mul_le_mul_of_nonneg_right (by linarith) hℓ.le
  have h1 := H1 ε θ hε (lt_min he1 hel) hθ
  have h2 := H2 ε θ hε (lt_min he2 hel) hθ
  have h6 := H6 ε hε (lt_min he6 hel)
  -- the prepared tag alphabet
  set q := (Fintype.card (FiniteCut.PreparedSliceTag nm ng
    ⌊max C 1 * ε ^ (-(Q * B'.Hhi))⌋₊ A) : ℝ) with hqdef
  have hq : q ≤ ε ^ (-ν) := by
    rcases (Nat.cast_nonneg (α := ℝ) _ : (0 : ℝ) ≤ q).lt_or_eq with hqpos | hq0
    · have hlog : Real.log q ≤ Real.log (ε ^ (-ν)) := by
        rw [log_rpow_neg_eq hε]
        exact h6
      exact (Real.log_le_log_iff hqpos (Real.rpow_pos_of_pos hε _)).mp hlog
    · have hq00 : q = 0 := by
        rw [hqdef]
        exact hq0.symm
      rw [hq00]
      exact Real.rpow_nonneg hε.le _
  have hq1 : q ≤ ε ^ (-(1 : ℝ)) :=
    hq.trans (Real.rpow_le_rpow_of_exponent_ge hε hel.le (by linarith))
  refine ⟨by nlinarith, by nlinarith, H3 ε hε he3, H4 ε hε he4, H5 ε hε he5, h6, hq, hq1,
    H7 ε hε he7, H8 ε hε he8⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
