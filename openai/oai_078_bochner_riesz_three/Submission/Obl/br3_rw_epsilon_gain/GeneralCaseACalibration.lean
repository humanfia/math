-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralCaseACalibration.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralWindowBudget

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

/-- Calibrate all moment, far-pair and window coefficient losses before the
palette length, then transfer them to every admissible projection mesh. -/
theorem caseA_calibration {s θ γ η : ℝ} (hs : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hγ : 0 < γ) (hη : 0 < η) :
    ∃ ℓ ν d₀ ε' : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 ∧
      0 < d₀ ∧ 0 < ε' ∧ ε' ≤ 1 ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 52 ∧
      ∀ r ε₀ ε κ d L δ : ℝ, 0 < r → r ≤ r₀ →
      0 ≤ ε₀ → ε₀ ≤ ε' → 0 ≤ ε → ε ≤ ε' → 0 ≤ κ → κ ≤ ε' →
      0 ≤ d → d ≤ d₀ → L ≤ r ^ (-(2 * s) - ε₀) →
      0 < δ → δ ≤ 1 → δ ≤ 2 * r ^ γ →
      r ≤ r ^ ℓ ∧ r ^ (-κ) * (r ^ ℓ) ^ (θ - s) ≤ 1 / 2 ∧
      ε + κ ≤ ν * (θ - s) / 64 ∧
      let Z := windowCountConstant r s ε (r ^ ℓ) (r ^ (-ν)) L
      max (max 27 (lineFrostmanConstant r s ε (r ^ ℓ) (r ^ (-ν)) L d (palBase r n)))
        (winK0J r s ε d Z) ≤ δ ^ (-η) ∧
      twoEndedConst r κ ε ≤ δ ^ (-η) ∧
      winC2 r s ε d Z * 2 ^ s ≤ δ ^ (-((1 - s) / 2)) := by
  have hs1 : s < 1 := hsθ.trans_le hθ
  have hβ : 0 < θ - s := sub_pos.mpr hsθ
  let μ := min η ((1 - s) / 2)
  have hμ : 0 < μ := lt_min hη (by positivity)
  let σ := γ * μ / 4
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let τ := min (γ * μ / 1000) (1 / 10)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hτγ : τ ≤ γ * μ / 1000 := min_le_left _ _
  let ℓ := min 1 τ
  have hℓ : 0 < ℓ := lt_min zero_lt_one hτ
  have hℓ1 : ℓ ≤ 1 := min_le_left _ _
  have hℓτ : ℓ ≤ τ := min_le_right _ _
  let ε' := min 1 (min τ (min (ℓ * (θ - s) / 2) (τ * (θ - s) / 128)))
  have hε' : 0 < ε' := lt_min zero_lt_one (lt_min hτ (lt_min (by positivity) (by positivity)))
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'τ : ε' ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hε'far : ε' ≤ ℓ * (θ - s) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε'moment : ε' ≤ τ * (θ - s) / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨rN, hrN, hrN1, hnum⟩ := caseA_moment_constants_le_power hs hs1.le hσ
  obtain ⟨rT, hrT, _, htransfer⟩ :=
    small_loss_transfer hγ hμ (by norm_num : (0 : ℝ) ≤ 1) (D := 2) (by norm_num)
  obtain ⟨rF, hrF, hfar⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := ℓ * (θ - s) / 2) (B := 1 / 2) (by positivity) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (8 / σ) 1)
  have hN₀pos : 0 < N₀ := by
    have hh : (1 : ℝ) < N₀ := (le_max_right _ _).trans_lt hN₀
    exact_mod_cast (show (0 : ℝ) < N₀ by linarith)
  refine ⟨ℓ, τ, τ, ε', hℓ, hℓ1, hτ, hτ1, hτ, hε', hε'1, N₀, hN₀pos, ?_⟩
  intro n hn
  have hnR : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hsize : 8 / σ ≤ (n : ℝ) := (le_max_left _ _).trans (hN₀.le.trans hnR)
  refine ⟨min rN (min rT (min rF (1 / 52))),
    lt_min hrN (lt_min hrT (lt_min hrF (by norm_num))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro r ε₀ ε κ d L δ hr hsmall hε₀ hε₀small hε hεsmall hκ hκsmall hd hdsmall hL hδ hδ1 hδr
  have hrN' := hsmall.trans (min_le_left _ _)
  have hrT' := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrF' := hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr1 : r ≤ 1 := hrN'.trans hrN1
  have hετ := hεsmall.trans hε'τ
  have hε₀τ := hε₀small.trans hε'τ
  have hκτ := hκsmall.trans hε'τ
  have hℓs : ℓ * s ≤ τ := by nlinarith only [hℓ.le, hℓτ, hs1.le]
  have hbudget : 26 * ε + ε₀ + ℓ * s + τ + 4 * d + κ ≤ σ / 2 := by
    dsimp only [σ]
    linarith only [hετ, hε₀τ, hℓs, hκτ, hdsmall, hτγ, hτ]
  have hb := hnum r hr hrN' ε ε₀ ℓ τ d κ L n hε hε₀ hℓ.le hτ.le hd hκ hL hsize hbudget
  have hfit : r ^ (-σ) ≤ δ ^ (-μ) := by
    simpa only [one_mul] using htransfer r δ σ hr hrT' hδ hδr
      (by dsimp only [σ]; nlinarith only [hγ, hμ])
  have hηpow : δ ^ (-μ) ≤ δ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left _ _))
  have hepow : δ ^ (-μ) ≤ δ ^ (-((1 - s) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_right _ _))
  have hrℓ : r ≤ r ^ ℓ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1 hℓ1
  have hfar' : r ^ (-κ) * (r ^ ℓ) ^ (θ - s) ≤ 1 / 2 := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    exact (Real.rpow_le_rpow_of_exponent_ge hr hr1
      (by linarith only [hκsmall.trans hε'far])).trans (hfar r hr hrF')
  have hmoment : ε + κ ≤ τ * (θ - s) / 64 := by
    linarith only [hεsmall.trans hε'moment, hκsmall.trans hε'moment]
  exact ⟨hrℓ, hfar', hmoment, hb.1.trans (hfit.trans hηpow),
    hb.2.1.trans (hfit.trans hηpow), hb.2.2.trans (hfit.trans hepow)⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
