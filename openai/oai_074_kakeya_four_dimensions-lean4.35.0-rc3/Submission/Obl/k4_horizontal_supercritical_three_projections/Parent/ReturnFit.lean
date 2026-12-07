/-
Adapted from this LOT tree o203, session x0699, commit 4341160d,
Submission/Obl/k4_horizontal_supercritical_rate_candidates/ReturnFit.lean (namespace
Submission.Obl.k4_horizontal_supercritical_rate_candidates renamed to
Submission.Obl.k4_horizontal_supercritical_three_projections.Parent).
-/
import Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.Polynomials
import Submission.Obl.k4_scalar_candidate_original_return.Core.Cells

namespace Submission.Obl.k4_horizontal_supercritical_three_projections.Parent

open MvPolynomial Set

noncomputable section

/-- A scalar fit returns to the original trajectory after the first intercept
is sliced. The additional error is the explicit Lipschitz reconstruction cost. -/
theorem returnedPredictor_fit_bound (G : MvPolynomial (Fin 2) ℝ)
    (hG : G.totalDegree ≤ 2) (b : Fin 6 → ℝ)
    {pc qc pa D t χ ζ B R F a : ℝ} (hD : 0 < D) (hR : 1 ≤ R)
    (ht : t ∈ Icc (0 : ℝ) 1) (hc : ∀ m, |G.coeff m| ≤ B)
    (hp : |b 0 - pa| ≤ χ) (he : |b 4 + b 0| ≤ ζ)
    (hscalar : |scalarParameter t ((b 0 - pc) / D) ((b 1 - qc) / D)| ≤ R)
    (hphysical : |((b 1 + t * b 4) - qc + t * (2 * pc - pa)) / D| ≤ R)
    (hfit : |b 2 + t * b 5 -
      eval ![t, scalarParameter t ((b 0 - pc) / D) ((b 1 - qc) / D)] G| ≤ F * a) :
    |eval (trajectory b t) (returnedPredictor pc qc pa D G)| ≤
      F * a + 10 * B * (1 + R) * ((ζ + χ) / D) := by
  let rs := scalarParameter t ((b 0 - pc) / D) ((b 1 - qc) / D)
  let rp := ((b 1 + t * b 4) - qc + t * (2 * pc - pa)) / D
  have htR : |t| ≤ R := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans hR
  have hxs : ∀ i : Fin 2, |(![t, rs] : Fin 2 → ℝ) i| ≤ R := by
    intro i
    fin_cases i
    · exact htR
    · exact hscalar
  have hxp : ∀ i : Fin 2, |(![t, rp] : Fin 2 → ℝ) i| ≤ R := by
    intro i
    fin_cases i
    · exact htR
    · exact hphysical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0)
  have hdist : |rs - rp| ≤ (ζ + χ) / D := by
    rw [abs_sub_comm]
    exact scalarParameter_return_bound b pc qc pa D t χ ζ hD ht hp he
  have hdiff : |eval ![t, rs] G - eval ![t, rp] G| ≤
      10 * B * (1 + R) * ((ζ + χ) / D) := by
    have h := Submission.Obl.k4_scalar_candidate_original_return.Cells.quad_lipschitz
      G hG hc ![t, rs] ![t, rp] hxs hxp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hret : eval (trajectory b t) (returnedPredictor pc qc pa D G) =
      b 2 + t * b 5 - eval ![t, rp] G := by
    rw [eval_returnedPredictor]
    change b 2 + t * b 5 -
      eval ![t, (b 1 + t * b 4 - qc + (2 * pc - pa) * t) / D] G = _
    have heq : (b 1 + t * b 4 - qc + (2 * pc - pa) * t) / D = rp := by
      dsimp [rp]
      ring
    rw [heq]
  rw [hret]
  exact (abs_sub_le _ (eval ![t, rs] G) _).trans (add_le_add hfit hdiff)

end

end Submission.Obl.k4_horizontal_supercritical_three_projections.Parent
