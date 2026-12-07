/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/SharpBudgets.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.LocalBudgets
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ReverseBalls

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

namespace Pruning

/-- The sharp count threshold has the reverse-fibre exponent `d-t`.
The common pencil-cell population has already cancelled at this stage. -/
theorem sharp_threshold_of_power {ρ w η d t α τ eps ca K S P : ℝ}
    (hρ : 0 < ρ) (hw : 0 < w) (hw1 : w ≤ 1) (hα : 0 ≤ α)
    (hca : 0 < ca) (hK : 0 ≤ K) (hP : 0 < P)
    (hS : S ≤ ρ ^ (-η) * w ^ d * P)
    (hbudget : 2 * K * (24 : ℝ) ^ (t - α) * ρ ^ (eps - α - η - τ) ≤ ca) :
    S * K < (ρ ^ (-eps) * w ^ (d - t) * P * ρ ^ t) *
      (ca * (3 * (8 * ρ / w)) ^ (-t + α)) * ρ ^ τ := by
  let B := ca * (24 : ℝ) ^ (-t + α) * ρ ^ (-eps + α + τ)
  let W := w ^ (d - α) * P
  have hB : 0 < B := by dsimp [B]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hp24 : (24 : ℝ) ^ (t - α) * (24 : ℝ) ^ (-t + α) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 24)]
    simp only [show t - α + (-t + α) = 0 by ring, Real.rpow_zero]
  have hpρ : ρ ^ (eps - α - η - τ) * ρ ^ (-eps + α + τ) = ρ ^ (-η) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hcoef : 2 * K * ρ ^ (-η) ≤ B := by
    have h := mul_le_mul_of_nonneg_right hbudget
      (show 0 ≤ (24 : ℝ) ^ (-t + α) * ρ ^ (-eps + α + τ) by positivity)
    calc
      _ = 2 * K * (((24 : ℝ) ^ (t - α) * (24 : ℝ) ^ (-t + α)) *
          (ρ ^ (eps - α - η - τ) * ρ ^ (-eps + α + τ))) := by rw [hp24, hpρ]; ring
      _ ≤ B := by simpa only [B, mul_assoc, mul_left_comm, mul_comm] using h
  have hwpow : w ^ d ≤ w ^ (d - α) :=
    Real.rpow_le_rpow_of_exponent_ge hw hw1 (by linarith)
  have hchart : (3 * (8 * ρ / w)) ^ (-t + α) =
      (24 : ℝ) ^ (-t + α) * ρ ^ (-t + α) * w ^ (t - α) := by
    rw [show 3 * (8 * ρ / w) = 24 * ρ / w by ring,
      Real.div_rpow (by positivity : (0 : ℝ) ≤ 24 * ρ) hw.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 24) hρ.le, div_eq_mul_inv,
      ← Real.rpow_neg hw.le, show -(-t + α) = t - α by ring]
  have hρpow : ρ ^ (-eps) * ρ ^ t * ρ ^ (-t + α) * ρ ^ τ = ρ ^ (-eps + α + τ) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have hwpow' : w ^ (d - t) * w ^ (t - α) = w ^ (d - α) := by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  have hrhs : (ρ ^ (-eps) * w ^ (d - t) * P * ρ ^ t) *
      (ca * (3 * (8 * ρ / w)) ^ (-t + α)) * ρ ^ τ = B * W := by
    rw [hchart]
    calc
      _ = ca * (24 : ℝ) ^ (-t + α) *
          (ρ ^ (-eps) * ρ ^ t * ρ ^ (-t + α) * ρ ^ τ) *
          (w ^ (d - t) * w ^ (t - α)) * P := by ring
      _ = _ := by rw [hρpow, hwpow']; dsimp [B, W]; ring
  rw [hrhs]
  calc
    S * K ≤ (ρ ^ (-η) * w ^ d * P) * K := mul_le_mul_of_nonneg_right hS hK
    _ = (K * ρ ^ (-η)) * (w ^ d * P) := by ring
    _ ≤ (K * ρ ^ (-η)) * W := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hwpow hP.le) (mul_nonneg hK (Real.rpow_nonneg hρ.le _))
    _ ≤ B * W / 2 := by nlinarith [mul_le_mul_of_nonneg_right hcoef hW.le]
    _ < B * W := by nlinarith [mul_pos hB hW]

/-- The fixed bin coefficient and the logarithmic population cutoff fit
the count budget at small scales. The exponent reserve is chosen first. -/
theorem exists_sharp_threshold_budget {eps α η τ ν t : ℝ}
    (hgap : α + η + τ + ν < eps) :
    ∀ C Q ca : ℝ, 0 < C → 0 < Q → 0 < ca → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ J : ℕ, 1 ≤ J →
        (J : ℝ) ^ 2 ≤ C * ρ ^ (-ν) →
        2 * (128 * J * Q) * (24 : ℝ) ^ (t - α) * ρ ^ (eps - α - η - τ) ≤ ca := by
  intro C Q ca hC hQ hca
  obtain ⟨D, hD, hsmall⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < eps - α - η - τ - ν by linarith)
      (show 0 < (256 * C * Q * (24 : ℝ) ^ (t - α)) / ca by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD J hJ hJcost
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJcost' : (J : ℝ) ≤ C * ρ ^ (-ν) := by nlinarith
  have hsmall' : 256 * C * Q * (24 : ℝ) ^ (t - α) *
      ρ ^ (eps - α - η - τ - ν) ≤ ca := by
    apply (div_le_one hca).mp
    convert hsmall ρ hρ hρD using 1
    ring
  calc
    _ ≤ 2 * (128 * (C * ρ ^ (-ν)) * Q) * (24 : ℝ) ^ (t - α) *
        ρ ^ (eps - α - η - τ) := by gcongr
    _ = 256 * C * Q * (24 : ℝ) ^ (t - α) * ρ ^ (eps - α - η - τ - ν) := by
      rw [show eps - α - η - τ - ν = -ν + (eps - α - η - τ) by ring, Real.rpow_add hρ]
      ring
    _ ≤ ca := hsmall'

/-- A fixed positive reserve pays for independently chosen input, pruning
and population-cutoff losses. All chart constants follow the exponents. -/
theorem exists_chart_budget_of_reserve {ζ ηa η τ θ ν : ℝ}
    (hζ : 0 < ζ) (hηa : 0 < ηa) (hgap : η + τ + θ + ν < ζ * ηa) :
    ∀ B C Dr : ℝ, 0 < B → 0 < C → 0 < Dr → ∃ D : ℝ, 0 < D ∧
      ∀ ρ h : ℝ, 0 < ρ → ρ < D → 0 < h → h ≤ ρ ^ ζ →
      ∀ J : ℕ, (J : ℝ) ^ 2 ≤ C * ρ ^ (-ν) →
        128 * ((J : ℝ) * J) * (B * ρ ^ (-(η + τ + θ))) ≤ (3 * h) ^ (-ηa) ∧
          3 * h < Dr := by
  intro B C Dr hB hC hDr
  obtain ⟨D₁, hD₁, hsmall₁⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < ζ * ηa - (η + τ + θ + ν) by linarith)
      (show 0 < (128 * B * C) * (3 : ℝ) ^ ηa by positivity)
  obtain ⟨D₂, hD₂, hsmall₂⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hζ
      (show 0 < 6 / Dr by positivity)
  refine ⟨min D₁ D₂, lt_min hD₁ hD₂, ?_⟩
  intro ρ h hρ hρD hh hhζ J hJ
  have hsmall1 := hsmall₁ ρ hρ (hρD.trans_le (min_le_left _ _))
  have hsmall2 := hsmall₂ ρ hρ (hρD.trans_le (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ 128 * (C * ρ ^ (-ν)) * (B * ρ ^ (-(η + τ + θ))) := by
        have hJ' : (J : ℝ) * J ≤ C * ρ ^ (-ν) := by simpa only [pow_two] using hJ
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' (by norm_num))
          (by positivity)
      _ = (128 * B * C) * ρ ^ (-(η + τ + θ + ν)) := by
        rw [show -(η + τ + θ + ν) = -ν + -(η + τ + θ) by ring, Real.rpow_add hρ]
        ring
      _ ≤ _ := coarse_power_tolerance hρ hh hηa.le hhζ hsmall1
  · have h6 : 6 * ρ ^ ζ ≤ Dr := by
      apply (div_le_one hDr).mp
      convert hsmall2 using 1
      ring
    nlinarith

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
