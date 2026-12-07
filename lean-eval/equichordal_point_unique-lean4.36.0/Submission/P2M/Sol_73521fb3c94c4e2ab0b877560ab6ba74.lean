import Submission.P2M.Context_063eab87119d48639dbba3d4905dc6f3
import Mathlib.Tactic
                     

theorem _root_.P2M_Sol_73521fb3c94c4e2ab0b877560ab6ba74.solution (μ P Q A d t : ℝ)
    (hμ : 0 < μ) (hμ1 : μ < 1) (hP : 0 < P) (hQ : 0 < Q)
    (hA : 0 < A) (hd : 0 < d) (ht : 0 ≤ t)
    (hsmall : A * t ^ 2 ≤ 1 / 2) (hsep : 8 * P * t ^ 2 ≤ d)
    (hbudget : 4 * Q ^ 2 ≤ P * (1 - μ ^ 2))
    (habsorb : 16 * P * μ ^ 2 ≤ A * d * (1 - μ ^ 2)) :
    let D := 1 - A * t ^ 2
    let Dμ := 1 - A * (μ * t) ^ 2
    let ε := 4 * P * (μ * t) ^ 2 / d
    0 < D ∧ D ≤ Dμ ∧ 0 ≤ ε ∧ ε ≤ 1 / 2 ∧
      P * (μ * t) ^ 2 / Dμ ^ 2 ≤ ε * d ∧
      (1 + ε) / (1 - ε) ≤ Dμ / D ∧
      P * (μ * t) ^ 2 / Dμ ^ 2 + 4 * (Q * t / D) ^ 2 ≤ P * t ^ 2 / D ^ 2 ∧
      P * t ^ 2 / D ^ 2 ≤ 4 * P * t ^ 2 ∧ Q * t / D ≤ 2 * Q * t := by
  dsimp only
  let D := 1 - A * t ^ 2
  let Dμ := 1 - A * (μ * t) ^ 2
  let ε := 4 * P * (μ * t) ^ 2 / d
  change 0 < D ∧ D ≤ Dμ ∧ 0 ≤ ε ∧ ε ≤ 1 / 2 ∧
    P * (μ * t) ^ 2 / Dμ ^ 2 ≤ ε * d ∧
    (1 + ε) / (1 - ε) ≤ Dμ / D ∧
    P * (μ * t) ^ 2 / Dμ ^ 2 + 4 * (Q * t / D) ^ 2 ≤ P * t ^ 2 / D ^ 2 ∧
    P * t ^ 2 / D ^ 2 ≤ 4 * P * t ^ 2 ∧ Q * t / D ≤ 2 * Q * t
  have hmule : μ ^ 2 ≤ 1 := by nlinarith
  have hscale : (μ * t) ^ 2 ≤ t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hmule (sq_nonneg t)]
  have hDlow : (1 : ℝ) / 2 ≤ D := by dsimp [D]; linarith
  have hDpos : 0 < D := by linarith
  have hDupper : D ≤ 1 := by dsimp [D]; nlinarith [mul_nonneg hA.le (sq_nonneg t)]
  have hDDμ : D ≤ Dμ := by
    dsimp [D, Dμ]
    nlinarith [mul_le_mul_of_nonneg_left hscale hA.le]
  have hDμlow : (1 : ℝ) / 2 ≤ Dμ := hDlow.trans hDDμ
  have heps0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hepsd : ε * d = 4 * P * (μ * t) ^ 2 := by
    dsimp [ε]
    exact div_mul_cancel₀ _ hd.ne'
  have hepshalf : ε ≤ 1 / 2 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [hepsd]
    nlinarith [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4 * P by positivity)]
  have hinput : P * (μ * t) ^ 2 / Dμ ^ 2 ≤ ε * d := by
    rw [hepsd]
    calc
      P * (μ * t) ^ 2 / Dμ ^ 2 ≤ P * (μ * t) ^ 2 / (1 / 2 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
      _ = 4 * P * (μ * t) ^ 2 := by ring
  have hepsbudget : 4 * ε ≤ A * (1 - μ ^ 2) * t ^ 2 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    calc
      4 * ε * d = 16 * P * (μ * t) ^ 2 := by rw [mul_assoc, hepsd]; ring
      _ ≤ A * d * (1 - μ ^ 2) * t ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right habsorb (sq_nonneg t)]
      _ = A * (1 - μ ^ 2) * t ^ 2 * d := by ring
  have hdistort : (1 + ε) / (1 - ε) ≤ Dμ / D := by
    calc
      (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
        apply (div_le_iff₀ (show 0 < 1 - ε by linarith)).mpr
        nlinarith [mul_nonneg heps0 (show 0 ≤ 1 - 2 * ε by linarith)]
      _ ≤ Dμ / D := by
        apply (le_div_iff₀ hDpos).mpr
        have hepsD := mul_le_mul_of_nonneg_left hDupper heps0
        dsimp [D, Dμ] at *
        nlinarith
  have hhorizontal : P * (μ * t) ^ 2 / Dμ ^ 2 + 4 * (Q * t / D) ^ 2 ≤
      P * t ^ 2 / D ^ 2 := by
    calc
      P * (μ * t) ^ 2 / Dμ ^ 2 + 4 * (Q * t / D) ^ 2 ≤
          P * (μ * t) ^ 2 / D ^ 2 + 4 * (Q * t / D) ^ 2 := by
        gcongr
      _ = (P * μ ^ 2 + 4 * Q ^ 2) * t ^ 2 / D ^ 2 := by field_simp
      _ ≤ P * t ^ 2 / D ^ 2 := by
        gcongr
        nlinarith [hbudget]
  have hhorizontalSmall : P * t ^ 2 / D ^ 2 ≤ 4 * P * t ^ 2 := by
    calc
      P * t ^ 2 / D ^ 2 ≤ P * t ^ 2 / (1 / 2 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
      _ = 4 * P * t ^ 2 := by ring
  have hverticalSmall : Q * t / D ≤ 2 * Q * t := by
    calc
      Q * t / D ≤ Q * t / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hDlow
      _ = 2 * Q * t := by ring
  exact ⟨hDpos, hDDμ, heps0, hepshalf, hinput, hdistort,
    hhorizontal, hhorizontalSmall, hverticalSmall⟩

