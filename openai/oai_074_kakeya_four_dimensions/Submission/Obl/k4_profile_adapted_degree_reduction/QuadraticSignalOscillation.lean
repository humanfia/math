import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Lib.K4PotentialGroupSources.HiddenError

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MvPolynomial

noncomputable section

/-- A fine base cell and one ORIGINAL hidden bin control the quadratic
signal. Hidden curvature is charged only at the actual chart scale. -/
theorem quadratic_signal_pair_bound
    (Q : Po) (hQ : Q.totalDegree ≤ 2) (z z' : Fin 3 → ℝ) (w w' : ℝ)
    {κ Bv oldWidth width baseError : ℝ}
    (hκ : 0 ≤ κ) (hB : 0 < Bv) (hold : 0 < oldWidth)
    (hw : 0 ≤ width) (hsmall : width ≤ oldWidth)
    (hbase : |eval (Fin.snoc z w') Q-eval (Fin.snoc z' w') Q| ≤ baseError)
    (hhidden : |w-w'| ≤ width/Bv)
    (hfirst : |eval (Fin.snoc z w) (pderiv (3 : Fin 4) Q)| ≤ κ*Bv)
    (hsecond : |eval (Fin.snoc z w) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) Q))| ≤ κ*Bv^2/oldWidth) :
    |eval (Fin.snoc z w) Q-eval (Fin.snoc z' w') Q| ≤ baseError+2*κ*width := by
  have hh := Submission.Lib.K4PotentialGroupSources.HiddenError.coordinate_difference_bound
    Q hQ (Fin.snoc z w) (by simpa [Fin.snoc] using hhidden) hfirst hsecond
  have heq : Function.update (Fin.snoc z w) (3 : Fin 4) w' = (Fin.snoc z w' : Fin 4 → ℝ) := by
    ext i
    fin_cases i <;> simp [Fin.snoc]
  rw [heq] at hh
  have halg : κ*Bv*(width/Bv)+(κ*Bv^2/oldWidth)*(width/Bv)^2/2 =
      κ*width+(κ/2)*(width^2/oldWidth) := by field_simp <;> ring
  rw [halg] at hh
  have hsq : width^2/oldWidth ≤ width := by
    apply (div_le_iff₀ hold).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hw]
  have hhid : |eval (Fin.snoc z w) Q-eval (Fin.snoc z w') Q| ≤ 2*κ*width := by
    apply hh.trans
    have hh' := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ κ/2)
    nlinarith only [hh',mul_nonneg hκ hw]
  have htri := abs_sub_le (eval (Fin.snoc z w) Q) (eval (Fin.snoc z w') Q) (eval (Fin.snoc z' w') Q)
  exact htri.trans ((add_le_add hhid hbase).trans_eq (by ring))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
