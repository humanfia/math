import Submission.P2M.Context_38e54daccbfe4cc0aa66ed5ee6f1c714
import Submission.Theorems.Thm_Geometry_Equichordal_fan_rational_majorant_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanSlopeTransfer_perturbation_bound
import Mathlib.Tactic
                                                                     
                                                                            
                     

open Geometry.Equichordal

-- The same constants control both signed predecessor branches.
theorem _root_.P2M_Sol_514b15770cc943aba05916b6bf818d4f.solution (b c : ℂ) (μ P Q A d t ρ : ℝ) (s : Bool) (q : ℂ × ℂ)
    (hμ : 0 < μ) (hμ1 : μ < 1) (hP : 0 < P) (hQ : 0 < Q)
    (hA : 0 < A) (hd : 0 < d) (ht : 0 ≤ t)
    (hsmall : A * t ^ 2 ≤ 1 / 2) (hsep : 8 * P * t ^ 2 ≤ d)
    (hbudget : 4 * Q ^ 2 ≤ P * (1 - μ ^ 2))
    (habsorb : 16 * P * μ ^ 2 ≤ A * d * (1 - μ ^ 2))
    (hcm : d ≤ ‖c - b‖) (hcp : d ≤ ‖c + b‖)
    (hnext : d ≤ ‖(if s then 1 else -1) - c - b‖)
    (hfactor : μ * ‖fanSlopeTransfer b c‖ ≤ 1)
    (hρ : ρ ≤ 1) (hradius : 2 * Q * t < ρ)
    (hquad : ∀ w : ℂ, ‖w‖ < ρ → ‖fanDirectionFunction w - 1‖ ≤ 4 * ‖w‖ ^ 2)
    (hx : ‖q.1 - c‖ ≤ P * (μ * t) ^ 2 / (1 - A * (μ * t) ^ 2) ^ 2)
    (hw : ‖q.2‖ ≤ Q * (μ * t) / (1 - A * (μ * t) ^ 2)) :
    q ∈ fanPredecessorDomain b ∧
      ‖(fanPredecessor b s q).1 - ((if s then 1 else -1) - c)‖ ≤
        P * t ^ 2 / (1 - A * t ^ 2) ^ 2 ∧
      ‖(fanPredecessor b s q).2‖ ≤ Q * t / (1 - A * t ^ 2) ∧
      d / 2 ≤ ‖(fanPredecessor b s q).1 - b‖ := by
  let D := 1 - A * t ^ 2
  let Dμ := 1 - A * (μ * t) ^ 2
  let ε := 4 * P * (μ * t) ^ 2 / d
  obtain ⟨hD, hDDμ, heps0, hepshalf, hinput, hdistort, hhorizontal, hxsimple, hwsimple⟩ :=
    fan_rational_majorant_bounds μ P Q A d t hμ hμ1 hP hQ hA hd ht
      hsmall hsep hbudget habsorb
  have hDμ : 0 < Dμ := lt_of_lt_of_le hD hDDμ
  have heps1 : ε < 1 := by dsimp [ε]; linarith
  have hpert := fanSlopeTransfer_perturbation_bound b c q.1 d ε hd hcm hcp
    heps0 heps1 (hx.trans hinput)
  have hcenter : ‖fanSlopeTransfer b c‖ ≤ 1 / μ := by
    apply (le_div_iff₀ hμ).mpr
    nlinarith only [hfactor]
  have hdistort0 : 0 ≤ (1 + ε) / (1 - ε) := by positivity
  have hslope : ‖fanSlopeTransfer b q.1‖ ≤ (1 / μ) * (Dμ / D) :=
    hpert.2.trans (mul_le_mul hcenter hdistort hdistort0 (by positivity))
  let w := fanSlopeTransfer b q.1 * q.2
  have hwout : ‖w‖ ≤ Q * t / D := by
    calc
      ‖w‖ = ‖fanSlopeTransfer b q.1‖ * ‖q.2‖ := norm_mul _ _
      _ ≤ ((1 / μ) * (Dμ / D)) * (Q * (μ * t) / Dμ) :=
        mul_le_mul hslope hw (norm_nonneg _) (by positivity)
      _ = Q * t / D := by field_simp
  have hwradius : ‖w‖ < ρ := hwout.trans_lt (hwsimple.trans_lt hradius)
  have hdomain : q ∈ fanPredecessorDomain b :=
    ⟨hpert.1, hwradius.trans_le hρ⟩
  have hsign : ‖(if s then 1 else -1 : ℂ)‖ = 1 := by cases s <;> simp
  have hxout : ‖(fanPredecessor b s q).1 - ((if s then 1 else -1) - c)‖ ≤
      P * t ^ 2 / D ^ 2 := by
    calc
      ‖(fanPredecessor b s q).1 - ((if s then 1 else -1) - c)‖ =
          ‖-(q.1 - c) + (if s then 1 else -1) * (fanDirectionFunction w - 1)‖ := by
        congr 1
        dsimp [fanPredecessor, w]
        ring
      _ ≤ ‖q.1 - c‖ + ‖fanDirectionFunction w - 1‖ := by
        simpa only [norm_neg, norm_mul, hsign, one_mul] using
          norm_add_le (-(q.1 - c)) ((if s then 1 else -1) * (fanDirectionFunction w - 1))
      _ ≤ P * (μ * t) ^ 2 / Dμ ^ 2 + 4 * (Q * t / D) ^ 2 := by
        apply add_le_add hx
        exact (hquad w hwradius).trans (by gcongr)
      _ ≤ P * t ^ 2 / D ^ 2 := hhorizontal
  refine ⟨hdomain, hxout, hwout, ?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub ((if s then 1 else -1 : ℂ) - c)
    (fanPredecessor b s q).1 b
  rw [norm_sub_rev ((if s then 1 else -1 : ℂ) - c) (fanPredecessor b s q).1] at htri
  have hxsmall := hxout.trans hxsimple
  linarith

