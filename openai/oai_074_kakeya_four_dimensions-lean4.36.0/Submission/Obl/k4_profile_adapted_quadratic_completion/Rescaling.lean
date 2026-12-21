import Submission.Obl.k4_profile_adapted_quadratic_completion.Model
import Submission.Obl.k4_finite_affine_candidate_return.Path

namespace Submission.Obl.k4_profile_adapted_quadratic_completion
open MeasureTheory MvPolynomial Set
open Submission.Lib.K4XInterface
noncomputable section

/-- Rescale the original quadratic test, retaining every original line
and every original lower-derivative witness. -/
theorem rescaled_chart_bounds {Nk κ K r fine B : ℝ} {Mp Dp Mc T : ℕ} {j : ℝ}
    {Ev : Set Event} {c u : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} {R : MvPolynomial (Fin 4) ℝ}
    {A : Set Line} {F : Set Event} {ex : Prop}
    (hchart : gchart Nk Mp Dp κ T j r B Ev c u Q R A F ex)
    (hNk : 1 ≤ Nk) (hM : Mp ≤ Mc) (hκ : 0 < κ) (hK : 0 < K) (hκK : κ ≤ K)
    (hB : 0 ≤ B) (hfine : 0 < fine) (hcoarse : fine ≤ gδ Nk r)
    (hvalue : κ ^ 2 * gδ Nk r ≤ K ^ 2 * fine) :
    let R' : MvPolynomial (Fin 4) ℝ := C (κ / K) * R
    R'.totalDegree ≤ 2 ∧ (∀ e, |R'.coeff e| ≤ Nk ^ Mc) ∧
    (∀ l ∈ A, ∀ t ∈ Icc (j / (2 : ℝ) ^ T) ((j + 1) / (2 : ℝ) ^ T),
      |eval (gx l t) R'| ≤ K * fine ∧
      |eval (gx l t) (pderiv 3 R')| ≤ K * B ∧
      |eval (gx l t) (pderiv 3 (pderiv 3 R'))| ≤ K * B ^ 2 / fine) ∧
    (∀ p ∈ F, B / K ≤ |eval (gx p.1 p.2) (pderiv 3 R')|) := by
  dsimp only
  have hdelta : 0 < gδ Nk r := gδ_pos Nk r
  have hθ0 : 0 ≤ κ / K := div_nonneg hκ.le hK.le
  have hθ1 : κ / K ≤ 1 := (div_le_one hK).mpr hκK
  have hθκ : κ / K * κ ≤ K := by
    calc
      _ ≤ 1 * κ := mul_le_mul_of_nonneg_right hθ1 hκ.le
      _ ≤ K := by simpa using hκK
  have hd (S : MvPolynomial (Fin 4) ℝ) :
      pderiv (3 : Fin 4) (C (κ / K) * S) = C (κ / K) * pderiv 3 S := by
    simp
  rcases hchart with ⟨_, _, _, _, hR, hcoeff, _, _, _, hgeo, hF, _⟩
  refine ⟨(totalDegree_mul _ _).trans (by simpa using hR), ?_, ?_, ?_⟩
  · intro e
    rw [coeff_C_mul, abs_mul, abs_of_nonneg hθ0]
    calc
      _ ≤ 1 * Nk ^ Mp := mul_le_mul hθ1 (hcoeff e) (abs_nonneg _) (by norm_num)
      _ ≤ Nk ^ Mc := by simpa using pow_le_pow_right₀ hNk hM
  · intro l hl t ht
    obtain ⟨_, hv, hfirst, hsecond⟩ := (hgeo l hl).2.2 t ht
    simp only [hd, map_mul, eval_C, abs_mul, abs_of_nonneg hθ0]
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ ≤ κ / K * (κ * gδ Nk r) := mul_le_mul_of_nonneg_left hv hθ0
        _ = (κ ^ 2 * gδ Nk r) / K := by ring
        _ ≤ (K ^ 2 * fine) / K := div_le_div_of_nonneg_right hvalue hK.le
        _ = K * fine := by field_simp
    · calc
        _ ≤ κ / K * (κ * B) := mul_le_mul_of_nonneg_left hfirst hθ0
        _ = (κ / K * κ) * B := by ring
        _ ≤ K * B := mul_le_mul_of_nonneg_right hθκ hB
    · calc
        _ ≤ κ / K * (κ * B ^ 2 / gδ Nk r) := mul_le_mul_of_nonneg_left hsecond hθ0
        _ = (κ / K * κ) * B ^ 2 / gδ Nk r := by ring
        _ ≤ K * B ^ 2 / gδ Nk r := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hθκ (sq_nonneg B)) hdelta.le
        _ ≤ K * B ^ 2 / fine := div_le_div_of_nonneg_left (by positivity) hfine hcoarse
  · intro p hp
    have hf := (hF p hp).2.2.2
    rw [hd, map_mul, eval_C, abs_mul, abs_of_nonneg hθ0]
    calc
      B / K = κ / K * (B / κ) := by field_simp
      _ ≤ κ / K * |eval (gx p.1 p.2) (pderiv 3 R)| :=
        mul_le_mul_of_nonneg_left hf hθ0

/-- A rescaled true path chart returns the literal direct candidate on the
whole original assignment as soon as the two scalar budgets hold. -/
theorem directCandidate_of_rescaled_path_entry
    {W m Mp Dp Mc : ℕ} {Nk L κ₁ δ₀ σ : ℝ}
    {p : Submission.Obl.k4_finite_affine_candidate_return.PathData W}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Line} {E : Fin W → Set Event}
    {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    (hNk : 1 ≤ Nk) (hM : Mp ≤ Mc) (H : Fin W → Set Event)
    (d₁ ρ gain ε ag : ℝ) (b : Fin p.C)
    (hgain : gain ≤ ag) (hag : ag ≤ 1 / 8)
    (hdepth : p.r (p.lev b) + 2 * ag * L ≤ L) (hB : 0 ≤ B (p.world b))
    (hslack : p.κ ≤ Nk ^ (ρ * gain * L + ε))
    (hcoarse : gδ Nk (p.r (p.lev b) + ag * L) ≤ gδ Nk (p.r (p.lev b)))
    (hvalue : p.κ ^ 2 * gδ Nk (p.r (p.lev b)) ≤
      (Nk ^ (ρ * gain * L + ε)) ^ 2 * gδ Nk (p.r (p.lev b) + ag * L))
    (hmass : ENNReal.ofReal (Nk ^ (-((d₁ * ag + ρ * gain) * L) - ε) /
        (2 : ℝ) ^ p.T (p.lev b)) * ν (p.world b) (p.assigned b) ≤
      ((ν (p.world b)).prod volume) (H (p.world b) ∩ p.counted b)) :
    DirectCandidate Nk L W ν B Mc d₁ ρ gain ε p.r p.T p.C p.lev p.world p.bin p.assigned H := by
  have hκ : 0 < p.κ := lt_of_lt_of_le one_pos hp.one_le_slack
  have hK : 0 < Nk ^ (ρ * gain * L + ε) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hdeg, hcoeff, hfit, hfloor⟩ := rescaled_chart_bounds (hp.chart b) hNk hM hκ hK hslack
    hB (gδ_pos Nk _) hcoarse hvalue
  refine ⟨b, ag, hgain, hag, hdepth,
    C (p.κ / Nk ^ (ρ * gain * L + ε)) * p.test b, p.assigned b,
    hdeg, hcoeff, (hp.chart b).2.2.2.2.2.2.1, subset_rfl, hfit, ?_⟩
  apply hmass.trans (measure_mono ?_)
  intro z hz
  obtain ⟨_, hzA, hzt, _⟩ := hp.counted_support b z hz.2
  exact ⟨hz.1, hzA, hzt, hfloor z hz.2⟩

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
