import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF
import Submission.CM163EliminationSecondRowsB

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

theorem secondIdentityLeft_length : secondIdentityLeft.length = 15 := by
  decide +kernel

theorem secondIdentityRight_length : secondIdentityRight.length = 15 := by
  decide +kernel

theorem second_elimination_identity_data :
    secondIdentityLeft = secondIdentityRight := by
  apply List.ext_get (secondIdentityLeft_length.trans
    secondIdentityRight_length.symm)
  intro n hnLeft hnRight
  have hn : n < 15 := by simpa [secondIdentityLeft_length] using hnLeft
  simp only [List.get_eq_getElem]
  interval_cases n
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row0
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row1
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row2
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row3
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row4
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row5
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row6
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row7
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row8
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row9
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row10
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row11
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row12
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row13
  · rw [← List.getD_eq_getElem secondIdentityLeft [] hnLeft,
      ← List.getD_eq_getElem secondIdentityRight [] hnRight]
    simpa [secondIdentityRight] using second_elimination_identity_row14

theorem second_elimination_identity {R : Type*} [CommRing R] (x y : R) :
    bivariateEval x y secondSData *
        (x ^ 8 * y ^ 4 + x ^ 4 * y ^ 8 + 16) +
      bivariateEval x y secondTData *
        bivariateEval x y firstRemainderData =
      sparseEval x secondDData := by
  have h := congrArg (bivariateEval x y) second_elimination_identity_data
  simp only [secondIdentityLeft, secondIdentityRight,
    bivariateEval_addFast, bivariateEval_mulFast] at h
  norm_num [bivariateEval, sparseEval, guilleraSmallFactorData] at h
  ring_nf at h ⊢
  exact h

end CM163EliminationCertificate
