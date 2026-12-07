import Submission.QExpansion41

namespace Submission.Helpers

open PowerSeries

noncomputable def phi41PrincipalPartFormal
    (positive : Bool) : PowerSeries ℂ :=
  (Array.range 43).foldl (fun total yDegree ↦
    total + X ^ (1722 - 41 * yDegree) *
      (phi41RowPartFormal positive yDegree *
        PowerSeries.expand 41 (by norm_num)
          (jRegularFormal ^ yDegree))) 0

lemma phi41PrincipalFormal_eq_parts :
    phi41PrincipalFormal =
      phi41PrincipalPartFormal true -
        phi41PrincipalPartFormal false := by
  let originalStep := fun (total : PowerSeries ℂ) (yDegree : Nat) ↦
    total + X ^ (1722 - 41 * yDegree) *
      (phi41RowFormal yDegree *
        PowerSeries.expand 41 (by norm_num)
          (jRegularFormal ^ yDegree))
  let partStep := fun (positive : Bool)
      (total : PowerSeries ℂ) (yDegree : Nat) ↦
    total + X ^ (1722 - 41 * yDegree) *
      (phi41RowPartFormal positive yDegree *
        PowerSeries.expand 41 (by norm_num)
          (jRegularFormal ^ yDegree))
  have h := Array.foldl_induction (as := Array.range 43)
    (motive := fun i original ↦
      original =
        (Array.range i).foldl (partStep true) 0 -
          (Array.range i).foldl (partStep false) 0)
    (init := (0 : PowerSeries ℂ)) (by
      rw [show Array.range 0 = #[] by
        exact Array.range_eq_empty_iff.mpr rfl]
      simp) (f := originalStep) (by
      intro i original horiginal
      have hiElem : (Array.range 43)[i] = i.1 := by
        exact Array.getElem_range i.2
      have htrue :
          (Array.range (i + 1)).foldl (partStep true) 0 =
            partStep true ((Array.range i).foldl (partStep true) 0) i := by
        rw [Array.range_succ, Array.foldl_append, foldl_singleton]
      have hfalse :
          (Array.range (i + 1)).foldl (partStep false) 0 =
            partStep false ((Array.range i).foldl (partStep false) 0) i := by
        rw [Array.range_succ, Array.foldl_append, foldl_singleton]
      rw [hiElem, htrue, hfalse, horiginal]
      simp only [originalStep, partStep]
      rw [phi41RowFormal_eq_parts, sub_mul, mul_sub]
      abel)
  change (Array.range 43).foldl originalStep 0 =
    (Array.range 43).foldl (partStep true) 0 -
      (Array.range 43).foldl (partStep false) 0
  simpa only [Array.size_range] using h

lemma represents_phi41PrincipalPart (positive : Bool) :
    Represents 1765
      (tsOfNatDigits 1765 (phi41PrincipalDigits positive))
      (phi41PrincipalPartFormal positive) := by
  let arrayStep := fun (total : List Nat) (yDegree : Nat) ↦
    digitAdd total (digitShift (1722 - 41 * yDegree)
      (digitMul (phi41RowDigits positive yDegree)
        (digitExpand 41 (powerDigitsAt yDegree))))
  let formalStep := fun (total : PowerSeries ℂ) (yDegree : Nat) ↦
    total + X ^ (1722 - 41 * yDegree) *
      (phi41RowPartFormal positive yDegree *
        PowerSeries.expand 41 (by norm_num)
          (jRegularFormal ^ yDegree))
  have h := fold_range_relation 43 arrayStep formalStep
    (fun digits formal ↦
      Represents 1765 (tsOfNatDigits 1765 digits) formal)
    [] 0 (by
      rw [tsOfNatDigits_nil]
      exact represents_zero 1765) (by
      intro i hi digits formal htotal
      have hrow := represents_phi41RowPart positive i
      have hpower := represents_jRegularPower i hi
      have hexpand := represents_expand (p := 41) (by norm_num) hpower
      rw [tsExpand_tsOfNatDigits 1765 41 (by norm_num)] at hexpand
      have hproduct := represents_mul hrow hexpand
      rw [tsMul_tsOfNatDigits] at hproduct
      have hterm := represents_shift (s := 1722 - 41 * i) hproduct
      rw [tsShift_tsOfNatDigits] at hterm
      rw [← tsAdd_tsOfNatDigits]
      exact represents_add htotal hterm)
  change Represents 1765
    (tsOfNatDigits 1765 ((Array.range 43).foldl arrayStep []))
    ((Array.range 43).foldl formalStep 0)
  exact h

lemma represents_phi41PrincipalSeries :
    Represents 1765
      (phi41PrincipalSeries 1765) phi41PrincipalFormal := by
  have hpositive := represents_phi41PrincipalPart true
  have hnegative := represents_phi41PrincipalPart false
  have hdifference := represents_add hpositive
    (represents_scale (-1) hnegative)
  have hformal :
      phi41PrincipalPartFormal true +
          (((-1 : Int) : ℂ)) • phi41PrincipalPartFormal false =
        phi41PrincipalFormal := by
    norm_num only [Int.cast_neg, Int.cast_one]
    rw [phi41PrincipalFormal_eq_parts]
    module
  rw [hformal] at hdifference
  simpa [phi41PrincipalSeries] using hdifference

lemma coeff_phi41PrincipalFormal_eq_zero (i : Nat) (hi : i < 1765) :
    coeff i phi41PrincipalFormal = 0 := by
  have hrep := represents_phi41PrincipalSeries
  rw [phi41PrincipalSeries_zero] at hrep
  rw [hrep.2 i hi]
  simp [tsGet, tsZero, hi]

end Submission.Helpers
