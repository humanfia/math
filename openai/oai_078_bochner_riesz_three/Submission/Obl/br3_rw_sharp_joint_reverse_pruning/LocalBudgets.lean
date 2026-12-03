import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Config
/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/LocalBudgets.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.BlockCells
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CoarseBudget
import Submission.Obl.br3_rw_critical_endpoint.BootstrapParameters

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset

namespace Pruning

/-- One logarithmic population cutoff works for the original points and
all original pencils, independently of the block length. -/
theorem exists_original_population_layers {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 36 →
      ∃ J : ℕ, 1 ≤ J ∧ (J : ℝ) ^ 2 ≤ C * ρ ^ (-ν) ∧
        ∀ (η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Cfg ρ η s d P m T → P.card < 2 ^ J ∧ m < 2 ^ J := by
  obtain ⟨C, hC, hbound⟩ := Submission.Obl.br3_rw_critical_endpoint.Boot.exists_packing_layers hν
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hρsmall
  obtain ⟨J, hJ, hcut, hcost⟩ := hbound ρ hρ hρsmall
  refine ⟨J, hJ, hcost, ?_⟩
  intro η s d P m T hcfg
  have hρ1 : ρ ≤ 1 := by linarith
  have hP := Submission.Obl.br3_rw_critical_endpoint.Boot.card_le_of_separated
    hρ hρ1 P hcfg.2.1 hcfg.2.2.1
  obtain ⟨x, hx⟩ := hcfg.1
  have hT := hcfg.2.2.2.2.2 x hx
  have hL := Submission.Obl.br3_rw_critical_endpoint.Boot.card_le_of_separated
    hρ hρ1 (T x) hT.2.1 hT.2.2.1
  rw [hT.1] at hL
  exact ⟨by exact_mod_cast hP.trans_lt hcut, by exact_mod_cast hL.trans_lt hcut⟩

/-- An explicit coefficient pays for the original tolerance, deleted
fraction and point-prefix allowance in a localized chart. -/
theorem chart_coefficient {ρ η ε θ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) :
    8 * ρ ^ (-η) / (ρ ^ ε * ρ ^ θ) ≤ 26 * ρ ^ (-(η + ε + θ)) ∧
      26 * ρ ^ (-η) / ρ ^ ε ≤ 26 * ρ ^ (-(η + ε + θ)) ∧
      1 ≤ 26 * ρ ^ (-(η + ε + θ)) := by
  have heq : ρ ^ (-η) / (ρ ^ ε * ρ ^ θ) = ρ ^ (-(η + ε + θ)) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_sub hρ]
    congr 1
    ring
  have heq' : ρ ^ (-η) / ρ ^ ε = ρ ^ (-(η + ε)) := by
    rw [← Real.rpow_sub hρ]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc, heq]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hρ.le _)
  · rw [mul_div_assoc, heq']
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by norm_num)
  · have hp : 1 ≤ ρ ^ (-(η + ε + θ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
    linarith

/-- The sharp shifted-chart constants fit the same tolerance exponent. -/
theorem sharp_chart_coefficient {ρ η ε θ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) :
    288 * ρ ^ (-η) / (ρ ^ ε * ρ ^ θ) ≤ 288 * ρ ^ (-(η + ε + θ)) ∧
      26 * ρ ^ (-η) / ρ ^ ε ≤ 288 * ρ ^ (-(η + ε + θ)) ∧
      9 ≤ 288 * ρ ^ (-(η + ε + θ)) := by
  have heq : ρ ^ (-η) / (ρ ^ ε * ρ ^ θ) = ρ ^ (-(η + ε + θ)) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_sub hρ]
    congr 1
    ring
  have heq' : ρ ^ (-η) / ρ ^ ε = ρ ^ (-(η + ε)) := by
    rw [← Real.rpow_sub hρ]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc, heq]
  · rw [mul_div_assoc, heq']
    apply mul_le_mul
    · norm_num
    · exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    · positivity
    · norm_num
  · have hp : 1 ≤ ρ ^ (-(η + ε + θ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
    linarith

/-- Choose chart tolerances before all population cutoffs and all fixed
chart constants, under the explicit reserve for the point-prefix allowance. -/
theorem exists_local_chart_budget_gen {ζ ηa θ : ℝ}
    (hζ : 0 < ζ) (hηa : 0 < ηa) (hgap : θ < ζ * ηa) :
    ∃ η ε ν : ℝ, 0 < η ∧ 0 < ε ∧ 0 < ν ∧
      ∀ B C Dr : ℝ, 0 < B → 0 < C → 0 < Dr → ∃ D : ℝ, 0 < D ∧
        ∀ ρ h : ℝ, 0 < ρ → ρ < D → 0 < h → h ≤ ρ ^ ζ →
        ∀ J : ℕ, (J : ℝ) ^ 2 ≤ C * ρ ^ (-ν) →
          128 * ((J : ℝ) * J) * (B * ρ ^ (-(η + ε + θ))) ≤ (3 * h) ^ (-ηa) ∧
            3 * h < Dr := by
  let a := (ζ * ηa - θ) / 8
  have ha : 0 < a := by dsimp [a]; linarith
  have hreserve : 0 < ζ * ηa - (a + a + θ + a) := by dsimp [a]; linarith
  refine ⟨a, a, a, ha, ha, ha, ?_⟩
  intro B C Dr hB hC hDr
  obtain ⟨D₁, hD₁, hsmall₁⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hreserve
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
      _ ≤ 128 * (C * ρ ^ (-a)) * (B * ρ ^ (-(a + a + θ))) := by
        have hJ' : (J : ℝ) * J ≤ C * ρ ^ (-a) := by simpa only [pow_two] using hJ
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' (by norm_num))
          (by positivity)
      _ = (128 * B * C) * ρ ^ (-(a + a + θ + a)) := by
        rw [show -(a + a + θ + a) = -a + -(a + a + θ) by ring, Real.rpow_add hρ]
        ring
      _ ≤ _ := coarse_power_tolerance hρ hh hηa.le hhζ hsmall1
  · have h6 : 6 * ρ ^ ζ ≤ Dr := by
      apply (div_le_one hDr).mp
      convert hsmall2 using 1; ring
    nlinarith

/-- The earlier chart coefficient is a specialization of the common budget. -/
theorem exists_local_chart_budget {ζ ηa θ : ℝ}
    (hζ : 0 < ζ) (hηa : 0 < ηa) (hgap : θ < ζ * ηa) :
    ∃ η ε ν : ℝ, 0 < η ∧ 0 < ε ∧ 0 < ν ∧
      ∀ C Dr : ℝ, 0 < C → 0 < Dr → ∃ D : ℝ, 0 < D ∧
        ∀ ρ h : ℝ, 0 < ρ → ρ < D → 0 < h → h ≤ ρ ^ ζ →
        ∀ J : ℕ, (J : ℝ) ^ 2 ≤ C * ρ ^ (-ν) →
          128 * ((J : ℝ) * J) * (26 * ρ ^ (-(η + ε + θ))) ≤ (3 * h) ^ (-ηa) ∧
            3 * h < Dr := by
  obtain ⟨η, ε, ν, hη, hε, hν, hbudget⟩ := exists_local_chart_budget_gen hζ hηa hgap
  exact ⟨η, ε, ν, hη, hε, hν, fun C Dr hC hDr => hbudget 26 C Dr (by norm_num) hC hDr⟩

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
