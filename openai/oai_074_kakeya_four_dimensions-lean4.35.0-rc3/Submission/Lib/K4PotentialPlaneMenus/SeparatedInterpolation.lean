/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/SeparatedInterpolation.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Mathlib

namespace Submission.Lib.K4PotentialPlaneMenus

open Polynomial

noncomputable section

/-- Fixed-degree interpolation at separated bounded witnesses. The loss is
an explicit power of the witness separation, independent of coefficients. -/
theorem polynomial_bound_of_separated_values
    (q : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ q)
    (v : Fin (q + 1) → ℝ) (K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hv : ∀ i, |v i| ≤ K)
    (hsep : ∀ i j, i ≠ j → K⁻¹ ≤ |v i - v j|)
    (hsample : ∀ i, |p.eval (v i)| ≤ E) (x : ℝ) :
    |p.eval x| ≤ ((q : ℝ) + 1) * E * (K * (|x| + K)) ^ q := by
  classical
  have hK0 : 0 < K := by linarith
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hh := hsep i j hne
    rw [hij, sub_self, abs_zero] at hh
    exact (inv_pos.mpr hK0).not_ge hh
  have hdegree : p.degree < ((Finset.univ : Finset (Fin (q + 1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    apply Polynomial.degree_le_natDegree.trans_lt
    exact_mod_cast (show p.natDegree < q + 1 by omega)
  have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (q + 1))))
    hinj.injOn hdegree
  have hb (i : Fin (q + 1)) :
      |(Lagrange.basis Finset.univ v i).eval x| ≤ (K * (|x| + K)) ^ q := by
    simp only [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
    calc
      _ ≤ ∏ j ∈ (Finset.univ.erase i), K * (|x| + K) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          positivity
        · intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hsep' := hsep i j hji.symm
          have hinv : |(v i - v j)⁻¹| ≤ K := by
            rw [abs_inv]
            calc
              _ ≤ (K⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hK0) hsep'
              _ = K := inv_inv K
          have hnum : |x - v j| ≤ |x| + K :=
            (abs_sub _ _).trans (add_le_add le_rfl (hv j))
          simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X, abs_mul]
          exact mul_le_mul hinv hnum (abs_nonneg _) hK0.le
      _ = _ := by simp
  rw [hinterp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  calc
    _ ≤ ∑ i : Fin (q + 1), |p.eval (v i) * (Lagrange.basis Finset.univ v i).eval x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (q + 1), E * (K * (|x| + K)) ^ q := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hsample i) (hb i) (abs_nonneg _) hE
    _ = _ := by simp; ring

end

end Submission.Lib.K4PotentialPlaneMenus
