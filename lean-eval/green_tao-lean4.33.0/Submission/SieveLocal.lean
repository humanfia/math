import Submission.SieveLattice

open scoped BigOperators

namespace Submission.SieveLocal

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveExpansion
open Submission.SieveLattice

def assignmentCoordinateModulus {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (index : Fin forms) : ℕ :=
  (assignment index).1.lcm (assignment index).2

lemma assignmentCoordinateModulus_dvd_assignmentLcm
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) (index : Fin forms) :
    assignmentCoordinateModulus assignment index ∣ assignmentLcm assignment := by
  unfold assignmentCoordinateModulus assignmentLcm
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ index)

lemma assignmentCoordinateModulus_pos {level forms : ℕ}
    {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ divisorAssignments level forms) (index : Fin forms) :
    0 < assignmentCoordinateModulus assignment index := by
  have hBounds := assignment_bounds hAssignment index
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

lemma assignmentLcm_pos {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    0 < assignmentLcm assignment := by
  unfold assignmentLcm
  apply Finset.prod_pos
  intro index hIndex
  exact assignmentCoordinateModulus_pos hAssignment index

noncomputable def assignmentLocalDensity
    {arity forms level : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) : ℝ :=
  sieveConfigurationDensity (assignmentLcm_pos hAssignment)
    wModulus residue family assignment

lemma assignmentLocalDensity_nonnegative
    {arity forms level : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    0 ≤ assignmentLocalDensity wModulus residue family assignment hAssignment := by
  exact simultaneousDivisibilityDensity_nonnegative
    (assignmentLcm_pos hAssignment) assignment
      (wTrickedFormValue wModulus residue family)

lemma assignmentLocalDensity_le_one
    {arity forms level : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    assignmentLocalDensity wModulus residue family assignment hAssignment ≤ 1 := by
  exact simultaneousDivisibilityDensity_le_one
    (assignmentLcm_pos hAssignment) assignment
      (wTrickedFormValue wModulus residue family)

lemma castHom_eq_natCast_val {small large : ℕ} (hLarge : 0 < large)
    (hDvd : small ∣ large) (value : ZMod large) :
    ZMod.castHom hDvd (ZMod small) value = (value.val : ZMod small) := by
  letI : NeZero large := ⟨hLarge.ne'⟩
  calc
    ZMod.castHom hDvd (ZMod small) value =
        ZMod.castHom hDvd (ZMod small) (value.val : ZMod large) := by
          rw [value.natCast_zmod_val]
    _ = (value.val : ZMod small) :=
      map_natCast (ZMod.castHom hDvd (ZMod small)) value.val

lemma castHom_evalMod {arity small large : ℕ} (hDvd : small ∣ large)
    (form : AffineForm arity) (point : Fin arity → ZMod large) :
    ZMod.castHom hDvd (ZMod small) (form.evalMod point) =
      form.evalMod (fun index => ZMod.castHom hDvd (ZMod small) (point index)) := by
  unfold AffineForm.evalMod
  simp only [map_add, map_sum, map_intCast, map_mul]

lemma dvd_wTricked_val_iff_castHom_eq_zero
    {small large wModulus residue : ℕ} (hLarge : 0 < large)
    (hDvd : small ∣ large) (value : ZMod large) :
    small ∣ wModulus * value.val + residue ↔
      (wModulus : ZMod small) * ZMod.castHom hDvd (ZMod small) value + residue = 0 := by
  rw [castHom_eq_natCast_val hLarge hDvd value, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

lemma divisorPairIndicator_wTrick_eq_zero
    {wModulus residue : ℕ} (hResidue : residue.Coprime wModulus)
    (pair : ℕ × ℕ) (value : ℕ)
    (hNotCoprime : ¬wModulus.Coprime pair.1 ∨ ¬wModulus.Coprime pair.2) :
    divisorPairIndicator pair (wModulus * value + residue) = 0 := by
  rcases hNotCoprime with hFirst | hSecond
  · unfold divisorPairIndicator
    rw [divisibilityIndicator_eq_zero_of_not_coprime hResidue hFirst]
    simp
  · unfold divisorPairIndicator
    rw [divisibilityIndicator_eq_zero_of_not_coprime hResidue hSecond]
    simp

lemma assignmentIndicator_wTrick_eq_zero
    {forms wModulus residue : ℕ} (hResidue : residue.Coprime wModulus)
    (assignment : Fin forms → ℕ × ℕ) (values : Fin forms → ℕ)
    (hNotCoprime : ∃ index,
      ¬wModulus.Coprime (assignment index).1 ∨
        ¬wModulus.Coprime (assignment index).2) :
    assignmentIndicator assignment
        (fun index => wModulus * values index + residue) = 0 := by
  obtain ⟨index, hIndex⟩ := hNotCoprime
  unfold assignmentIndicator
  apply Finset.prod_eq_zero (Finset.mem_univ index)
  exact divisorPairIndicator_wTrick_eq_zero hResidue (assignment index)
    (values index) hIndex

lemma assignmentLocalDensity_eq_zero_of_not_coprime
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms)
    (hNotCoprime : ∃ index,
      ¬wModulus.Coprime (assignment index).1 ∨
        ¬wModulus.Coprime (assignment index).2) :
    assignmentLocalDensity wModulus residue family assignment hAssignment = 0 := by
  unfold assignmentLocalDensity sieveConfigurationDensity simultaneousDivisibilityDensity
  have hFunction :
      (fun point : Fin arity → ZMod (assignmentLcm assignment) =>
        assignmentIndicator assignment
          (wTrickedFormValue wModulus residue family point)) = fun _ => 0 := by
    funext point
    exact assignmentIndicator_wTrick_eq_zero hResidue assignment
      (fun index => ((family index).evalMod point).val) hNotCoprime
  rw [hFunction, configurationAverage_const]

end Submission.SieveLocal
