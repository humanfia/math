import Mathlib

namespace Submission.Obl.E197__exists_doubling_width_on_mixed_residues

open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- The smallest detected dyadic scale defines a measurable width. Advancing every detected
index by one doubles the width, even when the detected indices do not form an interval. -/
theorem exists_width_of_dyadic_tests {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (step : S → S) (detected : ℤ → Set S) (hm : ∀ k, MeasurableSet (detected k))
    (hex : ∀ᵐ P ∂μ, ∃ k, P ∈ detected k)
    (hbdd : ∀ᵐ P ∂μ, BddBelow {k | P ∈ detected k})
    (hstep : ∀ᵐ P ∂μ, ∀ k, P ∈ detected k ↔ step P ∈ detected (k + 1)) :
    ∃ w : S → ℝ, Measurable w ∧ (∀ᵐ P ∂μ, 0 < w P) ∧
      (∀ᵐ P ∂μ, w (step P) = 2 * w P) := by
  classical
  let scale (k : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ k)
  let test (k : ℤ) := (detected k).piecewise (fun _ ↦ scale k) (fun _ ↦ ⊤)
  let w (P : S) := (⨅ k, test k P).toReal
  have hmtest (k : ℤ) : Measurable (test k) :=
    Measurable.piecewise (hm k) measurable_const measurable_const
  have hw : Measurable w := (Measurable.iInf hmtest).ennreal_toReal
  have hvalue {P : S} {m : ℤ} (hmin : IsLeast {k | P ∈ detected k} m) :
      w P = (2 : ℝ) ^ m := by
    have hinf : (⨅ k, test k P) = scale m := by
      apply le_antisymm
      · exact (iInf_le (fun k ↦ test k P) m).trans_eq (ite_eq_left hmin.1)
      · refine le_iInf fun k ↦ ?_
        by_cases hk : P ∈ detected k
        · change scale m ≤ ite _ (scale k) ⊤
          rw [ite_eq_left hk]
          exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (hmin.2 hk))
        · simp [test, hk]
    simp [w, hinf, scale, ENNReal.toReal_ofReal (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)]
  have hmin : ∀ᵐ P ∂μ, ∃ m, IsLeast {k | P ∈ detected k} m := by
    filter_upwards [hex, hbdd] with P hP hb
    exact Int.exists_least_of_bdd hb hP
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [hmin] with P ⟨m, hm⟩
    rw [hvalue hm]
    positivity
  · filter_upwards [hmin, hstep] with P ⟨m, hm⟩ hshift
    have hnext : IsLeast {k | step P ∈ detected k} (m + 1) := by
      refine ⟨(hshift m).mp hm.1, ?_⟩
      intro k hk
      have hprev : P ∈ detected (k - 1) :=
        (hshift (k - 1)).mpr (by simpa using hk)
      have := hm.2 hprev
      omega
    rw [hvalue hm, hvalue hnext, zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_comm]

/-- The oscillations of a nonconstant profile at the dyadic translation times have a
first scale at which they exceed half their supremum. -/
theorem exists_width_of_shifted_oscillations {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (step : S → S) (d : ℤ → S → ℝ) (hm : ∀ k, Measurable (d k))
    (hbdd : ∀ᵐ P ∂μ, BddAbove (range (fun k ↦ d k P)))
    (hsmall : ∀ᵐ P ∂μ, Tendsto (fun k ↦ d k P) atBot (𝓝 0))
    (hpos : ∀ᵐ P ∂μ, ∃ k, 0 < d k P)
    (hstep : ∀ᵐ P ∂μ, ∀ k, d (k + 1) (step P) = d k P) :
    ∃ w : S → ℝ, Measurable w ∧ (∀ᵐ P ∂μ, 0 < w P) ∧
      (∀ᵐ P ∂μ, w (step P) = 2 * w P) := by
  let peak (P : S) := ⨆ k, d k P
  have hmPeak : Measurable peak := Measurable.iSup hm
  have hp : ∀ᵐ P ∂μ, 0 < peak P := by
    filter_upwards [hbdd, hpos] with P hb ⟨k, hk⟩
    exact hk.trans_le (le_ciSup hb k)
  refine exists_width_of_dyadic_tests μ step (fun k ↦ {P | peak P / 2 < d k P})
    (fun k ↦ measurableSet_lt (hmPeak.div_const 2) (hm k)) ?_ ?_ ?_
  · filter_upwards [hp] with P hP
    by_contra! hle
    have hle' : peak P ≤ peak P / 2 := ciSup_le hle
    linarith
  · filter_upwards [hsmall, hp] with P hs hP
    obtain ⟨b, hb⟩ := eventually_atBot.mp (hs.eventually_lt_const (half_pos hP))
    refine ⟨b, fun k hk ↦ le_of_not_gt fun hkb ↦ ?_⟩
    exact (hb k hkb.le).not_gt hk
  · filter_upwards [hstep] with P h
    have heq : peak (step P) = peak P :=
      ((Equiv.addRight (1 : ℤ)).iSup_comp (g := fun k ↦ d k (step P))).symm.trans
        (iSup_congr h)
    intro k
    rw [heq, h k]

end Submission.Obl.E197__exists_doubling_width_on_mixed_residues
