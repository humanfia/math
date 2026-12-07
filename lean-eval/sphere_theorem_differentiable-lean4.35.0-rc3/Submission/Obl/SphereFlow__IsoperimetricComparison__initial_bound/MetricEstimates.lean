import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.NormalCharts

open Set Metric Bundle
open scoped Manifold

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

noncomputable def planeComplex (p : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm p

lemma planeComplex_formula (p : ℝ × ℝ) : planeComplex p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := Complex.equivRealProdCLM_symm_apply p

lemma planeComplex_norm_sq (p : ℝ × ℝ) : ‖planeComplex p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [planeComplex_formula, Complex.normSq_apply, pow_two]

lemma norm_le_planeComplex (p : ℝ × ℝ) : ‖p‖ ≤ ‖planeComplex p‖ :=
  Complex.equivRealProd_apply_le (planeComplex p)

lemma sqrt_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |Real.sqrt x - 1| ≤ |x - 1| := by
  have hs := Real.sq_sqrt hx
  have hn := Real.sqrt_nonneg x
  rcases le_total 1 (Real.sqrt x) with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ Real.sqrt x - 1),
      abs_of_nonneg (by nlinarith : 0 ≤ x - 1)]
    nlinarith
  · rw [abs_of_nonpos (by linarith : Real.sqrt x - 1 ≤ 0),
      abs_of_nonpos (by nlinarith : x - 1 ≤ 0)]
    nlinarith

lemma determinant_density_error {a b c ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (ha : |a-1| ≤ ε) (hb : |b| ≤ ε) (hc : |c-1| ≤ ε) (hdet : 0 ≤ a*c-b^2) :
    |Real.sqrt (a*c-b^2) - 1| ≤ 3*ε := by
  have ha' := abs_le.mp ha
  have hc' := abs_le.mp hc
  have hb' : b ^ 2 ≤ ε ^ 2 := (sq_le_sq).mpr (by simpa [abs_of_nonneg hε] using hb)
  have hlo : (1-ε)*(1-ε) ≤ a*c :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hhi : a*c ≤ (1+ε)*(1+ε) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  apply (sqrt_sub_one_le hdet).trans
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg b]

lemma diagonal_norm_bound {B : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (hb : ∀ w, |B w w - (w.1*w.1+w.2*w.2)| ≤ ε*‖w‖*‖w‖)
    (hpos : ∀ w, 0 ≤ B w w) (w : ℝ × ℝ) :
    ‖planeComplex w‖ ≤ 2 * Real.sqrt (B w w) := by
  have h := (abs_le.mp (hb w)).1
  have hn : ‖w‖ ^ 2 ≤ ‖planeComplex w‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_planeComplex w)
  have he : ε * ‖w‖ ^ 2 ≤ (1/2) * ‖planeComplex w‖ ^ 2 :=
    mul_le_mul hsmall hn (sq_nonneg _) (by norm_num)
  have hs := Real.sq_sqrt (hpos w)
  have hp := planeComplex_norm_sq w
  have hl : ‖planeComplex w‖ ^ 2 ≤ (2*Real.sqrt (B w w)) ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hl

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
