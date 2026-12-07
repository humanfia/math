import Submission.TerminalCentralForm
import Mathlib.RingTheory.DividedPowers.RatAlgebra

open scoped BigOperators

namespace Submission.TerminalDividedExpansion

open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCenter Submission.Helpers
open Submission.TerminalCentralForm Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

abbrev FormIndex (L : ℕ) [NeZero L] :=
  IsingSite L ⊕ IsingBond L

noncomputable def centralFormTerm (i : Fin 4) (t : ℝ) :
    FormIndex L → CentralExterior (Terminal L)
  | Sum.inl p => centralSiteLocalForm p
  | Sum.inr e =>
      (t * terminalBondSign i e) •
        centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)

theorem sum_centralFormTerm (i : Fin 4) (t : ℝ) :
    ∑ a : FormIndex L, centralFormTerm i t a =
      centralTerminalForm i t := by
  rw [Fintype.sum_sum_type]
  rfl

noncomputable def normalizedPower (n : ℕ)
    (x : CentralExterior (Terminal L)) :
    CentralExterior (Terminal L) := by
  classical
  exact
    (DividedPowers.RatAlgebra.dividedPowers
      (⊤ : Ideal (CentralExterior (Terminal L)))).dpow n x

theorem normalizedPower_eq (n : ℕ)
    (x : CentralExterior (Terminal L)) :
    normalizedPower n x =
      Ring.inverse (n.factorial : CentralExterior (Terminal L)) * x ^ n := by
  classical
  simp [normalizedPower]

@[simp]
theorem normalizedPower_zero (x : CentralExterior (Terminal L)) :
    normalizedPower 0 x = 1 := by
  classical
  exact (DividedPowers.RatAlgebra.dividedPowers
    (⊤ : Ideal (CentralExterior (Terminal L)))).dpow_zero
      Submodule.mem_top

@[simp]
theorem normalizedPower_one (x : CentralExterior (Terminal L)) :
    normalizedPower 1 x = x := by
  classical
  exact (DividedPowers.RatAlgebra.dividedPowers
    (⊤ : Ideal (CentralExterior (Terminal L)))).dpow_one
      Submodule.mem_top

theorem normalizedPower_terminalForm_expansion
    (n : ℕ) (i : Fin 4) (t : ℝ) :
    normalizedPower n (centralTerminalForm i t) =
      ((Finset.univ : Finset (FormIndex L)).sym n).sum fun k =>
        ∏ a : FormIndex L,
          normalizedPower (Multiset.count a k) (centralFormTerm i t a) := by
  classical
  let hDP := DividedPowers.RatAlgebra.dividedPowers
    (⊤ : Ideal (CentralExterior (Terminal L)))
  rw [← sum_centralFormTerm]
  exact hDP.dpow_sum (fun _ _ => Submodule.mem_top)

theorem normalizedPower_centralSiteLocalForm_eq_zero
    (p : IsingSite L) {m : ℕ} (hm : 3 ≤ m) :
    normalizedPower m (centralSiteLocalForm p) = 0 := by
  rw [normalizedPower_eq,
    pow_eq_zero_of_le hm (centralSiteLocalForm_cube p), mul_zero]

theorem normalizedPower_centralSiteLocalForm_two
    (p : IsingSite L) :
    normalizedPower 2 (centralSiteLocalForm p) =
      centralSiteTopWedge p := by
  classical
  let hDP := DividedPowers.RatAlgebra.dividedPowers
    (⊤ : Ideal (CentralExterior (Terminal L)))
  change hDP.dpow 2 (centralSiteLocalForm p) = centralSiteTopWedge p
  have hpow :
      hDP.dpow 2 (centralSiteLocalForm p) =
        (Ring.inverse (Nat.factorial 2 : ℚ)) •
          centralSiteLocalForm p ^ 2 :=
    DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul
      (⊤ : Ideal (CentralExterior (Terminal L)))
      hDP Submodule.mem_top
  rw [hpow, centralSiteLocalForm_sq,
    ← Rat.cast_smul_eq_qsmul ℝ, ← smul_assoc]
  norm_num

theorem centralExternalTerm_sq
    (i : Fin 4) (t : ℝ) (e : IsingBond L) :
    centralFormTerm i t (Sum.inr e) ^ 2 = 0 := by
  simp only [centralFormTerm, Algebra.smul_def, pow_two]
  have hcomm :
      Commute
        (algebraMap ℝ (CentralExterior (Terminal L))
          (t * terminalBondSign i e))
        (centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)) :=
    Algebra.commutes _ _
  rw [hcomm.symm.mul_mul_mul_comm]
  rw [← pow_two
      (centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)),
    centralEdgeWedge_sq, mul_zero]

theorem normalizedPower_centralExternalTerm_eq_zero
    (i : Fin 4) (t : ℝ) (e : IsingBond L)
    {m : ℕ} (hm : 2 ≤ m) :
    normalizedPower m (centralFormTerm i t (Sum.inr e)) = 0 := by
  rw [normalizedPower_eq,
    pow_eq_zero_of_le hm (centralExternalTerm_sq i t e), mul_zero]

theorem expansionTerm_eq_zero_of_siteMultiplicity
    (i : Fin 4) (t : ℝ) (k : Multiset (FormIndex L))
    (p : IsingSite L) (hp : 3 ≤ Multiset.count (Sum.inl p) k) :
    (∏ a : FormIndex L,
      normalizedPower (Multiset.count a k) (centralFormTerm i t a)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl p))
  exact normalizedPower_centralSiteLocalForm_eq_zero p hp

theorem expansionTerm_eq_zero_of_edgeMultiplicity
    (i : Fin 4) (t : ℝ) (k : Multiset (FormIndex L))
    (e : IsingBond L) (he : 2 ≤ Multiset.count (Sum.inr e) k) :
    (∏ a : FormIndex L,
      normalizedPower (Multiset.count a k) (centralFormTerm i t a)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr e))
  exact normalizedPower_centralExternalTerm_eq_zero i t e he

end Submission.TerminalDividedExpansion
