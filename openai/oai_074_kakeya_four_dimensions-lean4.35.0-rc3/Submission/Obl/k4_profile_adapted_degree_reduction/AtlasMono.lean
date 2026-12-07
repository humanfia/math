import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Lib.K4XInterface.Charts

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

noncomputable section

/-- Increasing the atlas budgets and losses keeps every original assignment,
terminal list, deeper-packet list, and residual intersection unchanged. -/
theorem atlas_mono
    {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q Mf' Df' q' : ℕ} {α α' e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev}
    (hN : 1 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hM : Mf ≤ Mf') (hD : Df ≤ Df') (hq : q ≤ q') (hα : α ≤ α')
    (h : Δ Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H) :
    Δ Nk L W ω ν E B m s r T nw gain κ Mf' Df' q' α' e C lev γ j R A F H := by
  rcases h with ⟨i, β, hi, hsi, hsi', hβ, hβ', C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂,
    lst₂, hcount, hdisj, hlst, hcharts, hdeeper, hmass⟩
  have hMpow : Nk ^ Mf ≤ Nk ^ Mf' := pow_le_pow_right₀ hN hM
  have hαpow : Nk ^ α ≤ Nk ^ α' := Real.rpow_le_rpow_of_exponent_le hN hα
  refine ⟨i, β, hi, hsi, hsi', hβ, hβ', C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂,
    lst₂, hcount.trans hMpow, hdisj, fun w o => (hlst w o).trans hαpow, ?_, ?_, ?_⟩
  · intro b
    rcases hcharts b with ⟨hlev, hchart, hA, hF, hlo, hhi, hdeg, hcoef, hfit⟩
    refine ⟨hlev, ?_, hA, hF, ?_, hhi, hdeg.trans hq,
      fun a => (hcoef a).trans hMpow, ?_⟩
    · exact Submission.Lib.K4XInterface.gchart_mono hchart hN hM hD
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) α) hαpow
        (hB _) id
    · exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith)).trans hlo
    · intro l hl t ht
      exact (hfit l hl t ht).trans
        (mul_le_mul_of_nonneg_right hαpow
          (by dsimp only [δ]; positivity))
  · intro b hib hsep
    apply (hdeeper b hib ?_).trans hαpow
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      (by positivity : (0 : ℝ) ≤ 2 ^ T i)).trans hsep
  · apply le_trans ?_ hmass
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
        (inv_nonneg.mpr hκ)) (by norm_num)

end
end Submission.Obl.k4_profile_adapted_degree_reduction

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

/-- A degree bound can be enlarged without changing any other atlas datum. -/
theorem atlas_degree_mono
    {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q q' : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} (hq : q ≤ q')
    (h : Δ Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H) :
    Δ Nk L W ω ν E B m s r T nw gain κ Mf Df q' α e C lev γ j R A F H := by
  rcases h with ⟨i, β, hi, hsi, hsi', hβ, hβ', C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂,
    lst₂, hcount, hdisj, hlst, hcharts, hdeeper, hmass⟩
  refine ⟨i, β, hi, hsi, hsi', hβ, hβ', C₂, Χ, c₂, u₂, Q₂, A₂, F₂, P₂,
    lst₂, hcount, hdisj, hlst, ?_, hdeeper, hmass⟩
  intro b
  rcases hcharts b with ⟨hlev, hchart, hA, hF, hlo, hhi, hdeg, hcoef, hfit⟩
  exact ⟨hlev, hchart, hA, hF, hlo, hhi, hdeg.trans hq, hcoef, hfit⟩

/-- The reduction at degrees zero, one and two needs no geometric exit. -/
theorem reduction_of_degree_le_two
    (cc J D q : ℕ) (d₁ κ₁ S η ρ e : ℝ) (m : ℕ) (s : ℕ → ℝ)
    (gain δ₀ u0 : ℝ) (hq : q ≤ 2) :
    Red cc J D q d₁ κ₁ S η ρ e e m s gain δ₀ u0 := by
  intro N K L d W ω ν E P B f g G hpb hprofile Mp Dp Mf Df
  refine ⟨Mf, Df, 0, 0, ?_⟩
  intro Mi Di hMi hDi τ hτ α2 hα2 hα2'
  refine ⟨α2, hα2, hα2', 1, zero_lt_one, 0, ?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH hmass hatlas
  exact Or.inr (atlas_degree_mono hq hatlas)

end Submission.Obl.k4_profile_adapted_degree_reduction
