/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeUnitTests.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeUnitTests.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeDiscriminantControl
import Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.PolynomialSheets
import Submission.Lib.K4ContactNormalization.HomogeneousCorrection

/-! Actual native equations in unit base coordinates, with the original hidden variable. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_stable_native_signal_oscillation

noncomputable section

def originalUnitFullSubstitution {W : ℕ} (p : OriginalPath W) (b : Fin p.C) : Fin 4 → Poly :=
  Fin.snoc (fun j => rename Fin.castSucc (originalUnitSubstitution p b j)) (X 3)

theorem originalUnitFullSubstitution_degree {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (j : Fin 4) : (originalUnitFullSubstitution p b j).totalDegree ≤ 1 := by
  induction j using Fin.lastCases with
  | last =>
    change (X (3 : Fin 4) : Poly).totalDegree ≤ 1
    simp
  | cast j =>
    simpa only [originalUnitFullSubstitution,Fin.snoc_castSucc] using
      (totalDegree_rename_le Fin.castSucc (originalUnitSubstitution p b j)).trans
        (originalUnitSubstitution_degree p b j)

theorem pderiv_originalUnitFullSubstitution {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (j : Fin 4) :
    pderiv 3 (originalUnitFullSubstitution p b j) = if j = 3 then 1 else 0 := by
  induction j using Fin.lastCases with
  | last =>
    change pderiv 3 (X (3 : Fin 4) : Poly) = 1
    simp
  | cast j =>
    have hj : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
    simp only [originalUnitFullSubstitution,Fin.snoc_castSucc,
      Submission.Lib.K4ContactNormalization.pderiv_rename_base,hj,ite_false]

/-- Scaling the equation by B^{-1} controls its hidden derivative while
leaving the actual hidden coordinate unchanged. -/
def unitNativeTest {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (B : ℝ) (Q : Poly) : Poly :=
  C B⁻¹ * bind₁ (originalUnitFullSubstitution p b) Q

theorem unitNativeTest_degree {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B : ℝ) (Q : Poly) : (unitNativeTest p b B Q).totalDegree ≤ Q.totalDegree :=
  (totalDegree_mul _ _).trans (by
    rw [totalDegree_C,zero_add]
    exact totalDegree_bind₁_le_of_le_one _ (originalUnitFullSubstitution_degree p b) _)

theorem pderiv_unitNativeTest {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B : ℝ) (Q : Poly) :
    pderiv 3 (unitNativeTest p b B Q) = unitNativeTest p b B (pderiv 3 Q) := by
  have hchain := pderiv_bind₁_of_diagonal (originalUnitFullSubstitution p b) 3
    (by simp [pderiv_originalUnitFullSubstitution])
    (fun j hj => by simp [pderiv_originalUnitFullSubstitution,hj]) Q
  simp only [unitNativeTest,Derivation.leibniz,pderiv_C,smul_eq_mul,mul_zero,add_zero]
  rw [hchain]

theorem curvature_unitNativeTest {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B : ℝ) (Q : Poly) (hQ : Q.totalDegree ≤ 2) :
    curvature (unitNativeTest p b B Q) 3 = B⁻¹ * curvature Q 3 := by
  unfold curvature
  rw [pderiv_unitNativeTest,pderiv_unitNativeTest,second_pderiv_eq_curvature Q hQ]
  simp [unitNativeTest]

theorem eval_originalUnitFullSubstitution {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (x : Fin 3 → ℝ) (w : ℝ) :
    (fun j => eval (Fin.snoc x w) (originalUnitFullSubstitution p b j)) =
      Fin.snoc (fun j => eval x (originalUnitSubstitution p b j)) w := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    change eval (Fin.snoc x w) (X (3 : Fin 4)) = w
    rw [eval_X]
    rfl
  | cast j =>
    simp only [originalUnitFullSubstitution,Fin.snoc_castSucc,eval_rename,
      Function.comp_def]

theorem eval_unitNativeTest {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B : ℝ) (Q : Poly) (x : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc x w) (unitNativeTest p b B Q) = B⁻¹ *
      eval (Fin.snoc (fun j => eval x (originalUnitSubstitution p b j)) w) Q := by
  rw [unitNativeTest,map_mul,eval_C,eval_bind₁',eval_originalUnitFullSubstitution]

/-- The normalized equation has its exact original value at every hidden
coordinate over the actual observed base, not only at a chosen root. -/
theorem eval_unitNativeTest_at_original {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : ℝ) (Q : Poly)
    (z : Incidence) (w : ℝ) :
    eval (Fin.snoc (originalUnitBaseEncoding p b hQ hκ (basePoint z)) w)
      (unitNativeTest p b B Q) = B⁻¹ * eval (Function.update (point z.1 z.2) 3 w) Q := by
  rw [eval_unitNativeTest,eval_originalUnitSubstitution p b hQ hκ,
    MeasurableEquiv.symm_apply_apply]
  congr 1
  apply congrArg (fun x : Fin 4 → ℝ => eval x Q)
  funext j
  fin_cases j <;> rfl

/-- The simple-sheet interface's discriminant is exactly the original
unit-base discriminant whose coefficients were controlled by actual mass. -/
theorem disc_unitNativeTest {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B : ℝ) (hQ : (p.test b).totalDegree ≤ 2) :
    Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.disc
      (unitNativeTest p b B (p.test b)) = unitNativeDiscriminant p b B := by
  apply MvPolynomial.funext
  intro x
  rw [Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.eval_real_disc _
      ((unitNativeTest_degree p b B (p.test b)).trans hQ),
    pderiv_unitNativeTest,curvature_unitNativeTest p b B (p.test b) hQ,
    eval_unitNativeTest,eval_unitNativeTest,unitNativeDiscriminant,eval_bind₁']
  have hh := nativeDiscriminant_eval _ hQ B
    (Fin.snoc (fun j => eval x (originalUnitSubstitution p b j)) 0)
  simp only [Function.comp_def,Fin.snoc_castSucc] at hh
  rw [hh]
  ring

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
