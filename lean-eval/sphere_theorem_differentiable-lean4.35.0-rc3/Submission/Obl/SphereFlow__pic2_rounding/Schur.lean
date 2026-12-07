import Mathlib

/-!
The algebraic contraction in the quantitative Schur estimate.  If the covariant
derivative of curvature is close to the derivative of a variable multiple of the
round tensor, the contracted Bianchi identity bounds the derivative of that
multiple.  This is the dimension-dependent algebraic step only.
-/

namespace Submission.Obl.SphereFlow__pic2_rounding

open scoped BigOperators

/-- The components of the round algebraic curvature tensor. -/
def schurRound {n : ℕ} (i j k l : Fin n) : ℝ :=
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
    (if i = l then 1 else 0) * (if j = k then 1 else 0)

/-- Contracting a one-form times the round tensor gives `(n - 1)` times that form. -/
theorem schur_round_contraction {n : ℕ} (s : Fin n → ℝ) (a : Fin n) :
    (∑ i, ∑ k, s i * schurRound k i k a) = ((n : ℝ) - 1) * s a := by
  classical
  simp only [schurRound, ite_true, one_mul, mul_sub, Finset.sum_sub_distrib]
  have hfirst : (∑ i : Fin n, ∑ k : Fin n,
      s i * (if i = a then (1 : ℝ) else 0)) = (n : ℝ) * s a := by
    simp
  have hsecond : (∑ i : Fin n, ∑ k : Fin n,
      s i * ((if k = a then (1 : ℝ) else 0) * (if i = k then 1 else 0))) = s a := by
    simp
  rw [hfirst, hsecond]
  ring

/-- Contracted Bianchi isolates the derivative of the scalar multiple of the
round tensor, up to the covariant derivative of the curvature defect. -/
theorem schur_defect_contraction {n : ℕ}
    (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hbianchi : ∀ a, 2 * (∑ i, ∑ k, D i k i k a) =
      (n : ℝ) * ((n : ℝ) - 1) * s a) (a : Fin n) :
    2 * (∑ i, ∑ k, (D i k i k a - s i * schurRound k i k a)) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * s a := by
  simp only [Finset.sum_sub_distrib]
  rw [schur_round_contraction]
  nlinarith [hbianchi a]

/-- A component bound for the covariant derivative of the curvature defect
controls the derivative of the scalar curvature factor in dimensions at least three. -/
theorem schur_defect_bound {n : ℕ} (hn : 3 ≤ n)
    (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hbianchi : ∀ a, 2 * (∑ i, ∑ k, D i k i k a) =
      (n : ℝ) * ((n : ℝ) - 1) * s a)
    {ε : ℝ} (hdefect : ∀ a i j k l,
      |D a i j k l - s a * schurRound i j k l| ≤ ε) (a : Fin n) :
    |s a| ≤ (2 * (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * ε := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
    mul_pos (by linarith) (by linarith)
  have hsum : |∑ i, ∑ k, (D i k i k a - s i * schurRound k i k a)| ≤
      (n : ℝ) ^ 2 * ε := by
    calc
      _ ≤ ∑ i, |∑ k, (D i k i k a - s i * schurRound k i k a)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ k, |D i k i k a - s i * schurRound k i k a| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, ε :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hdefect i k i k a
      _ = _ := by simp; ring
  have heq := congrArg abs (schur_defect_contraction D s hbianchi a)
  simp only [abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at heq
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  calc
    |s a| * (((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        2 * |∑ i, ∑ k, (D i k i k a - s i * schurRound k i k a)| := by
      nlinarith [heq]
    _ ≤ 2 * ((n : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

/-- Three mutually orthogonal directions in the differential Bianchi identity
control each component of the derivative of the round curvature factor. -/
theorem schur_defect_bound_of_bianchi {n : ℕ} (hn : 3 ≤ n)
    (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hbianchi : ∀ a i j k l, D a i j k l + D i j a k l + D j a i k l = 0)
    {ε : ℝ} (hdefect : ∀ a i j k l,
      |D a i j k l - s a * schurRound i j k l| ≤ ε) (a : Fin n) :
    |s a| ≤ 3 * ε := by
  obtain ⟨b, hba, _⟩ := Fin.exists_ne_and_ne_of_two_lt a a (by omega)
  obtain ⟨c, hca, hcb⟩ := Fin.exists_ne_and_ne_of_two_lt a b (by omega)
  have h₁ := hdefect a b c b c
  have h₂ := hdefect b c a b c
  have h₃ := hdefect c a b b c
  have hb := hbianchi a b c b c
  simp only [schurRound, ite_true, ite_eq_right hcb, ite_eq_right hcb.symm,
    ite_eq_right hba.symm, ite_eq_right hca.symm,
    mul_one, mul_zero, sub_zero, sub_self] at h₁ h₂ h₃
  have hsum : |(D a b c b c - s a) + D b c a b c + D c a b b c| ≤ 3 * ε :=
    (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
  have heq : (D a b c b c - s a) + D b c a b c + D c a b b c = -s a := by linarith
  rwa [heq, abs_neg] at hsum

/-- The exact Schur conclusion at the level of curvature components. -/
theorem schur_factor_derivative_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hbianchi : ∀ a i j k l, D a i j k l + D i j a k l + D j a i k l = 0)
    (hround : ∀ a i j k l, D a i j k l = s a * schurRound i j k l) : s = 0 := by
  funext a
  have h := schur_defect_bound_of_bianchi hn D s hbianchi
    (ε := 0) (fun a i j k l => by rw [hround]; simp) a
  exact abs_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using h) (abs_nonneg _))

end Submission.Obl.SphereFlow__pic2_rounding
