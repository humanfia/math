import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData
import Submission.Lib.K4XInterface.Charts

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory MvPolynomial

noncomputable section

/-- The original line's own intercept, evaluated at the original block start. -/
def OwnFit (R : Po) (P : MvPolynomial (Fin 3) ℝ) (A : Set Ln)
    (T : ℕ) (j E : ℝ) : Prop :=
  ∀ l ∈ A, ∀ t ∈ Set.Icc (j / (2 : ℝ)^T) ((j+1) / (2 : ℝ)^T),
    |(eval (xp l t) R - eval (fun a : Fin 3 => xp l t a.castSucc) P) -
      (eval (xp l (j / (2 : ℝ)^T)) R -
        eval (fun a : Fin 3 => xp l (j / (2 : ℝ)^T) a.castSucc) P)| ≤ E

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q Mf' Df' q' : ℕ} {α α' e e' : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Changing only the potential models preserves all assignment geometry and
all original terminal/deeper-packet lists. The new fit and coefficient budget
are the only analytic inputs to this operation. -/
theorem AtlasData.Valid.map_models
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hM : Mf ≤ Mf') (hD : Df ≤ Df') (hα : α ≤ α')
    (P' : Fin d.C₂ → MvPolynomial (Fin 3) ℝ)
    (hdeg : ∀ b, (P' b).totalDegree ≤ q')
    (hcoef : ∀ b a, |(P' b).coeff a| ≤ Nk ^ Mf')
    (hfit : ∀ b, OwnFit (R (d.Χ b)) (P' b) (d.A₂ b) (T d.i) (j (d.Χ b))
      (Nk ^ α' * δ Nk (r d.i + e' * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk)))) :
    ({d with P₂ := P'}).Valid Nk L W ω ν E B m s r T nw gain κ Mf' Df' q' α' e'
      C lev γ j R A F H := by
  rcases hd with ⟨hi, hslo, hshi, hβ, hβ', hcount, hdisj, hlst, hcharts, hdeeper, hmass⟩
  have hMpow : Nk ^ Mf ≤ Nk ^ Mf' := pow_le_pow_right₀ hN hM
  have hαpow : Nk ^ α ≤ Nk ^ α' := Real.rpow_le_rpow_of_exponent_le hN hα
  refine ⟨hi, hslo, hshi, hβ, hβ', hcount.trans hMpow, hdisj,
    fun w o => (hlst w o).trans hαpow, ?_, ?_, ?_⟩
  · intro b
    rcases hcharts b with ⟨hlev, hchart, hA, hF, hlo, hhi, _, _, _⟩
    refine ⟨hlev, ?_, hA, hF, ?_, hhi, hdeg b, hcoef b, hfit b⟩
    · exact Submission.Lib.K4XInterface.gchart_mono hchart hN hM hD
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) α) hαpow
        (hB _) id
    · exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith)).trans hlo
  · intro b hib hsep
    apply (hdeeper b hib ?_).trans hαpow
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      (by positivity : (0 : ℝ) ≤ 2 ^ T d.i)).trans hsep
  · apply le_trans ?_ hmass
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
        (inv_nonneg.mpr hκ)) (by norm_num)


/-- Increasing only the atlas slack keeps the specified witness record. -/
theorem AtlasData.Valid.mono_slack
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w) (hα : α ≤ α') :
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α' e C lev γ j R A F H := by
  have hold := hd
  rcases hold with ⟨_, _, _, _, _, _, _, _, hcharts, _, _⟩
  apply hd.map_models hN hκ hB le_rfl le_rfl hα d.P₂
  · intro b
    exact (hcharts b).2.2.2.2.2.2.1
  · intro b
    exact (hcharts b).2.2.2.2.2.2.2.1
  · intro b l hl t ht
    exact ((hcharts b).2.2.2.2.2.2.2.2 l hl t ht).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN hα)
        (by dsimp only [δ]; positivity))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
