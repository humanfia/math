import Submission.Obl.br3_isotropic_uniform_rate_gap.HeavyPart
import Submission.Obl.br3_isotropic_uniform_rate_gap.LastTable
import Submission.Obl.br3_isotropic_uniform_rate_gap.LastGeom
import Submission.Obl.br3_isotropic_uniform_rate_gap.TwoSlope
import Submission.Obl.br3_isotropic_uniform_rate_gap.GapArith

/-!
# The last-block contradiction

A zero-aspect table whose velocities lie in strips of the child cells, and which is
near-saturated with the defect inherited from a strip part of mass `m₁ ≥ m₀`, cannot
exist at a small precision: the last-block test, the two-slope inequality, the counting
bounds and the heavy-cell bound contradict universality.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Obs

theorem last_block_contradiction {γ β κ δ ε h m₀ m₁ l d₀ η μ₀ s : ℝ} {n m : ℕ}
    {p : Fin n → Fin m → ℝ} {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (rS zS : ℤ × (ℤ × ℤ) → ℂ) (hrS : ∀ x, ‖rS x‖ = 1) (hzS : ∀ x, ‖zS x‖ ≤ 4)
    (hε : 0 < ε) (hε1 : ε < 1) (hβ2 : β ≤ 2) (hγ0 : 0 < γ) (hγβ : γ < β)
    (hl : 0 < l) (hl4 : l ≤ 1 / 4) (hεl : ε ^ l ≤ 1 / 8) (hs8 : 8 * ε ^ (1 - l) ≤ s)
    (hm₀ : 0 < m₀) (hm₀1 : m₀ ≤ 1) (hm₁ : m₀ ≤ m₁)
    (hd₀ : d₀ = (β - γ) / 40) (hη : η = (β - γ) / 40) (hμ₀ : μ₀ = (β - γ) / 8)
    (hδ : δ = m₀ * β * (β - γ) ^ 2 * l / 5120) (hκ : κ = δ)
    (hT : ZeroTable ε γ (h + Real.log (1 / m₁) / Real.log (1 / ε)) p V A₀ c r z w)
    (hU : UnivAt γ β κ ε)
    (hS : (h + β + κ) * Real.log (1 / ε) - ((δ + κ) * Real.log (1 / ε) + 4) / m₁ ≤
      tabScore p c)
    (hstrip : ∀ i j, 0 < p i j →
      |((V i - zS (childCell s (c j) (w j))) * rS (childCell s (c j) (w j))).im| ≤
        ε ^ (2 * l))
    (hL1 : finalThreshold β γ l m₀ ≤ Real.log (1 / ε))
    (hL2 : heavyThreshold β γ l m₀ ≤ Real.log (1 / ε)) : False := by
  classical
  have hℓ : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hβγ : 0 < β - γ := by linarith
  have hd₀pos : 0 < d₀ := by rw [hd₀]; positivity
  have hd₀1 : d₀ ≤ 1 := by rw [hd₀]; linarith
  have hηpos : 0 < η := by rw [hη]; positivity
  have hd : 0 < d₀ * l := mul_pos hd₀pos hl
  have hd2 : d₀ * l ≤ 1 / 2 := by
    have : d₀ * l ≤ 1 * (1 / 4) := mul_le_mul hd₀1 hl4 hl.le (by norm_num)
    linarith
  have hP : ∀ x, 0 ≤ lawOf p x := fun x => hT.1 x.1 x.2
  have hP1 : ∑ x, lawOf p x = 1 := by
    rw [Fintype.sum_prod_type]; exact hT.2.1
  -- the last-block test
  have hB := lastBlock_univ rS zS hrS hzS hε hε1 hl hl4 hεl hT hstrip hU
  -- the score comparison
  have hchain := score_sub_last_le hP hP1 Prod.fst Prod.snd
    (fun x : Fin n × Fin m => c x.2) (fun x => fineObs ε s rS (c x.2) (w x.2))
    (lastLabel ε l rS zS) (coarseIdx ε l) (fun ω ω' h => by rw [h])
    (fun ω ω' h => by
      simp only [fineObs, Prod.mk.injEq] at h
      exact h.2.1)
  have hΔ := coarse_time_condEnt hε hε1 hl (by linarith) hT
  have hHB := lastLabel_condEnt rS zS hrS hzS hε hε1 hl hl4 hεl hs8 hT hstrip
  have hE2 := E2_bound (d₀ := d₀) (s := s) rS zS hrS hε hε1 hl hl4 hd₀pos hd₀1 hT
  have hcoll := collision_le_heavy hP hP1 (fun x : Fin n × Fin m => fineObs ε s rS (c x.2) (w x.2))
    (fun x => gridIndex (ε ^ (d₀ * l)) (V x.1)) hηpos
    (fun x => ‖V x.1.1 - V x.2.1‖ < ε ^ (d₀ * l))
    (fun x hx => adjacent_of_close (Real.rpow_pos_of_pos hε _) hx)
  have hq0 : 0 ≤ ∑ x, if ‖V x.1.1 - V x.2.1‖ < ε ^ (d₀ * l) then
      star2 (lawOf p) (fun x => fineObs ε s rS (c x.2) (w x.2)) x else 0 := by
    apply sum_nonneg
    intro x _
    split_ifs
    · exact star2_nonneg hP _ x
    · exact le_rfl
  -- the heavy cells
  have hmY : fiberMass (lawOf p) (heavyLabel (lawOf p)
      (fun x : Fin n × Fin m => fineObs ε s rS (c x.2) (w x.2))
      (fun x => gridIndex (ε ^ (d₀ * l)) (V x.1)) η) true < μ₀ := by
    by_contra hge
    rw [not_lt] at hge
    have hμ₀pos : 0 < μ₀ := by rw [hμ₀]; positivity
    have hmYpos := hμ₀pos.trans_le hge
    obtain ⟨D', hD'def⟩ : ∃ D' : ℝ, D' = (h + Real.log (1 / m₁) / Real.log (1 / ε)) + β -
        tabScore p c / Real.log (1 / ε) := ⟨_, rfl⟩
    have hSD : ((h + Real.log (1 / m₁) / Real.log (1 / ε)) + β - D') * Real.log (1 / ε) ≤
        tabScore p c := by
      rw [hD'def]
      have : ((h + Real.log (1 / m₁) / Real.log (1 / ε)) + β -
          ((h + Real.log (1 / m₁) / Real.log (1 / ε)) + β -
            tabScore p c / Real.log (1 / ε))) * Real.log (1 / ε) = tabScore p c := by
        field_simp
        ring
      rw [this]
    have hhb := heavy_mass_bound hε hε1 hd hd2 hηpos hT hU hSD
      (fun j => fineObs ε s rS (c j) (w j)) hmYpos
    have hD' : D' * Real.log (1 / ε) ≤ Real.log (1 / m₁) - κ * Real.log (1 / ε) +
        ((δ + κ) * Real.log (1 / ε) + 4) / m₁ := by
      have e : D' * Real.log (1 / ε) = h * Real.log (1 / ε) + Real.log (1 / m₁) +
          β * Real.log (1 / ε) - tabScore p c := by
        rw [hD'def]; field_simp
      have e2 : (h + β + κ) * Real.log (1 / ε) =
          h * Real.log (1 / ε) + β * Real.log (1 / ε) + κ * Real.log (1 / ε) := by ring
      rw [e]
      rw [e2] at hS
      linarith
    exact heavy_arith hℓ hβ2 hγ0 hγβ hl hm₀ hm₀1 hm₁ hd₀ hη hμ₀ hδ hκ hD' hhb hge hL2
  exact final_arith hℓ hβ2 hγ0 hγβ hl hm₀ hm₀1 hm₁ hd₀ hη hμ₀ hδ hκ hS hB hchain hΔ hHB hE2
    hcoll hmY hq0 hL1

end Submission.Obl.br3_isotropic_uniform_rate_gap
