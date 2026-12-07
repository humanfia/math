import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedSlicePrecision
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentComposition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

/-- All relative composition costs, including the growing numerical
alphabet, fit one error chosen before the physical system. The alphabet
also satisfies the bound required for the native selected mass floor. -/
theorem uniform_prepared_cost_precision (B' : ClassBounds) (hB' : B'.Valid)
    (C Q : ℝ) (hC : 0 < C) (hQ : 0 ≤ Q) (nm ng : ℕ)
    (hnm : 0 < nm) (hng : 0 < ng) (A : Type*) [Fintype A] [Nonempty A]
    {ξ err : ℝ} (hξ : 0 ≤ ξ) (herr : 0 < err) (hξerr : 20 * ξ ≤ err) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < min ε₀ 1 →
      let ell := Real.log (1 / e)
      let q := Fintype.card (FiniteCut.PreparedSliceTag nm ng
        ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊ A)
      0 < q ∧ (q : ℝ) ≤ e ^ (-(1 : ℝ)) ∧
      ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / ell ≤ err ∧
      GeometricCutFamily.CurrentWinnerData.scoreCost q / ell ≤ err ∧
      (2 * ξ * ell + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
        (3 / 2 : ℝ) * Real.log q) / ell ≤ err := by
  let η : ℝ := min (err / 100) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηerr : η ≤ err / 100 := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨εN, hεN, htags⟩ := uniform_prepared_slice_tag_precision B' hB' C Q hC hQ
    nm ng hnm hng A hη
  let cr : ℝ := (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4)
  let cs : ℝ := 2 * Real.log 16 + (1 / 2 : ℝ) * Real.log 102487
  let ct : ℝ := 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4
  let L : ℝ := |cr| + |cs| + |ct| + 1
  have hcr : cr ≤ L := by dsimp only [L]; linarith [le_abs_self cr, abs_nonneg cs, abs_nonneg ct]
  have hcs : cs ≤ L := by dsimp only [L]; linarith [le_abs_self cs, abs_nonneg cr, abs_nonneg ct]
  have hct : ct ≤ L := by dsimp only [L]; linarith [le_abs_self ct, abs_nonneg cr, abs_nonneg cs]
  obtain ⟨εL, hεL, hcost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := L) (show 0 < err / 4 by positivity)
  refine ⟨min εN εL, lt_min hεN hεL, ?_⟩
  intro e he heps
  let ell := Real.log (1 / e)
  let q := Fintype.card (FiniteCut.PreparedSliceTag nm ng
    ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊ A)
  have he1 : e < 1 := heps.trans_le (min_le_right _ _)
  have hell : 0 < ell := Real.log_pos ((one_lt_div he).mpr he1)
  have hq : 0 < q := by
    dsimp only [q, FiniteCut.PreparedSliceTag]
    simp only [Fintype.card_prod, Fintype.card_fin]
    have ha : 0 < Fintype.card A := Fintype.card_pos
    positivity
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog : Real.log (q : ℝ) ≤ η * ell := htags e he
    (lt_min ((heps.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) he1)
  have hL : L / ell ≤ err / 4 := (hcost e he
    (lt_min ((heps.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)) he1)).le
  have hr : cr / ell ≤ err / 4 := (div_le_div_of_nonneg_right hcr hell.le).trans hL
  have hs : cs / ell ≤ err / 4 := (div_le_div_of_nonneg_right hcs hell.le).trans hL
  have ht : ct / ell ≤ err / 4 := (div_le_div_of_nonneg_right hct hell.le).trans hL
  have hlq : Real.log (q : ℝ) / ell ≤ err / 100 := by
    exact ((div_le_iff₀ hell).mpr hlog).trans hηerr
  have hcount : (q : ℝ) ≤ e ^ (-(1 : ℝ)) := by
    have hle : Real.log (q : ℝ) ≤ ell := by nlinarith only [hlog, hη1, hell]
    calc (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hqR).symm
      _ ≤ Real.exp ell := Real.exp_le_exp.mpr hle
      _ = e ^ (-(1 : ℝ)) := by
        rw [Real.rpow_def_of_pos he]
        dsimp only [ell]
        rw [one_div, Real.log_inv]
        congr 1
        ring
  have hscore : GeometricCutFamily.CurrentWinnerData.scoreCost q =
      cs + (7 / 2 : ℝ) * Real.log (q : ℝ) := by
    dsimp only [GeometricCutFamily.CurrentWinnerData.scoreCost, cs]
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (pow_ne_zero 2 hqR.ne'),
      Real.log_pow]
    ring
  refine ⟨hq, hcount, ?_, ?_, ?_⟩
  · change ξ + cr / ell ≤ err
    linarith only [hξerr, hr, herr]
  · change GeometricCutFamily.CurrentWinnerData.scoreCost q / ell ≤ err
    rw [hscore, add_div, mul_div_assoc]
    linarith only [hs, hlq, herr]
  · change (2 * ξ * ell + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log q) / ell ≤ err
    have hid : (2 * ξ * ell + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
        (3 / 2 : ℝ) * Real.log q) / ell =
        2 * ξ + ct / ell + (3 / 2 : ℝ) * (Real.log q / ell) := by
      dsimp only [ct]
      field_simp
      <;> ring
    rw [hid]
    linarith only [hξerr, ht, hlq, herr]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
