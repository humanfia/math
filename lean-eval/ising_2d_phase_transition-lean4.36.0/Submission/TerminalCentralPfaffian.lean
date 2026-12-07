import Submission.TerminalDividedExpansion

namespace Submission.TerminalCentralPfaffian

open Submission.ExteriorPfaffian
open Submission.ExteriorCenter
open Submission.TerminalCentralForm
open Submission.TerminalDividedExpansion
open Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

/-- The top-degree coefficient of a central exterior-algebra element. -/
noncomputable def centralTopCoefficient
    (x : CentralExterior (Terminal L)) : ℝ :=
  topCoefficient
    (x : ExteriorAlgebra ℝ (Coordinate (Terminal L)))

@[simp]
theorem centralTopCoefficient_zero :
    centralTopCoefficient
      (0 : CentralExterior (Terminal L)) = 0 := by
  simp [centralTopCoefficient]

@[simp]
theorem centralTopCoefficient_add
    (x y : CentralExterior (Terminal L)) :
    centralTopCoefficient (x + y) =
      centralTopCoefficient x + centralTopCoefficient y := by
  simp [centralTopCoefficient]

@[simp]
theorem centralTopCoefficient_smul
    (r : ℝ) (x : CentralExterior (Terminal L)) :
    centralTopCoefficient (r • x) =
      r * centralTopCoefficient x := by
  simp [centralTopCoefficient]

@[simp]
theorem centralTopCoefficient_sum
    {ι : Type*} [Fintype ι]
    (f : ι → CentralExterior (Terminal L)) :
    centralTopCoefficient (∑ i, f i) =
      ∑ i, centralTopCoefficient (f i) := by
  simp [centralTopCoefficient]

theorem centralTopCoefficient_normalizedPower
    (n : ℕ) (x : CentralExterior (Terminal L)) :
    centralTopCoefficient (normalizedPower n x) =
      topCoefficient
          ((x : ExteriorAlgebra ℝ (Coordinate (Terminal L))) ^ n) /
        n.factorial := by
  classical
  let hDP := DividedPowers.RatAlgebra.dividedPowers
    (⊤ : Ideal (CentralExterior (Terminal L)))
  change centralTopCoefficient (hDP.dpow n x) = _
  have hpow :
      hDP.dpow n x =
        (Ring.inverse (n.factorial : ℚ)) • x ^ n :=
    DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul
      (⊤ : Ideal (CentralExterior (Terminal L)))
      hDP Submodule.mem_top
  rw [hpow, ← Rat.cast_smul_eq_qsmul ℝ,
    centralTopCoefficient_smul]
  simp only [centralTopCoefficient, Subalgebra.coe_pow]
  norm_num [div_eq_mul_inv]
  rw [mul_comm]

/-- The normalized divided power of the terminal form is precisely its
exterior-algebra Pfaffian. -/
theorem centralTerminalCoefficient_eq_exteriorPfaffian
    (i : Fin 4) (t : ℝ) :
    centralTopCoefficient (L := L)
        (normalizedPower (2 * L ^ 2)
          (centralTerminalForm (L := L) i t)) =
      exteriorPfaffian (2 * L ^ 2) (terminalMatrix L i t) := by
  rw [centralTopCoefficient_normalizedPower]
  simp only [coe_centralTerminalForm, exteriorPfaffian]
  rw [skewTwoForm_eq_twoForm _ (terminalMatrix_swap L i t)]

end Submission.TerminalCentralPfaffian
