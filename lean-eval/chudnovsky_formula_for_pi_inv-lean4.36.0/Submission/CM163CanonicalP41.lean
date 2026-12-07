import Submission.CM163CofactorFinal
import Submission.CM163LargeFinal

set_option warningAsError false

noncomputable section

namespace CM163EliminationCertificate

open CM163Certificate Degree41Analytic Degree41Certificate
open CM163EliminationSparseData CM163SparsePolynomial

def sparseMonomialData (i j : Nat) (c : Int) :
    SparseBivariatePolynomial :=
  bivariateYShiftFast j [[(i, c)]]

def qRecordData (r : WeberRecord) : SparseBivariatePolynomial :=
  if r.1 % 2 = 0 then
    sparseMonomialData (r.1 / 2) (r.2.1 / 2) r.2.2
  else []

def rRecordData (r : WeberRecord) : SparseBivariatePolynomial :=
  if r.1 % 2 = 0 then []
  else sparseMonomialData ((r.1 - 1) / 2) ((r.2.1 - 1) / 2) (-r.2.2)

def qRecordsData : List WeberRecord → SparseBivariatePolynomial
  | [] => []
  | r :: rs => bivariateAddFast (qRecordData r) (qRecordsData rs)

def rRecordsData : List WeberRecord → SparseBivariatePolynomial
  | [] => []
  | r :: rs => bivariateAddFast (rRecordData r) (rRecordsData rs)

theorem q41Data_canonical :
    qRecordsData phi41ExpandedRecords = q41Data := by
  decide +kernel

theorem r41Data_canonical :
    rRecordsData phi41ExpandedRecords = r41Data := by
  decide +kernel

theorem eval_sparseMonomialData (x y : ℂ) (i j : Nat) (c : Int) :
    bivariateEval x y (sparseMonomialData i j c) =
      (c : ℂ) * x ^ i * y ^ j := by
  rw [sparseMonomialData, bivariateEval_yShiftFast]
  norm_num [bivariateEval, sparseEval]
  ring

theorem eval_qRecordData (x y : ℂ) (r : WeberRecord) :
    bivariateEval x y (qRecordData r) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (qHalfRecordTerm r) := by
  by_cases he : r.1 % 2 = 0
  · simp only [qRecordData, qHalfRecordTerm, ite_eq_left he,
      eval_sparseMonomialData]
    rw [eval_recordMonomial_complex]
    rfl
  · simp [qRecordData, qHalfRecordTerm, he, bivariateEval]

theorem eval_rRecordData (x y : ℂ) (r : WeberRecord) :
    bivariateEval x y (rRecordData r) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (rHalfRecordTerm r) := by
  rcases r with ⟨i, j, c⟩
  by_cases he : i % 2 = 0
  · simp [rRecordData, rHalfRecordTerm, he, bivariateEval]
  · simp only [rRecordData, rHalfRecordTerm, ite_eq_right he,
      eval_sparseMonomialData]
    rw [eval_recordMonomial_complex]
    simp only [halveOddRecordForR]

theorem eval_qRecordsData (x y : ℂ) (rs : List WeberRecord) :
    bivariateEval x y (qRecordsData rs) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (qHalfPolynomialOfRecords rs) := by
  induction rs with
  | nil => simp [qRecordsData, qHalfPolynomialOfRecords, bivariateEval]
  | cons r rs ih =>
      rw [qRecordsData, bivariateEval_addFast, eval_qRecordData, ih,
        qHalfPolynomialOfRecords, MvPolynomial.eval₂_add]

theorem eval_rRecordsData (x y : ℂ) (rs : List WeberRecord) :
    bivariateEval x y (rRecordsData rs) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (rHalfPolynomialOfRecords rs) := by
  induction rs with
  | nil => simp [rRecordsData, rHalfPolynomialOfRecords, bivariateEval]
  | cons r rs ih =>
      rw [rRecordsData, bivariateEval_addFast, eval_rRecordData, ih,
        rHalfPolynomialOfRecords, MvPolynomial.eval₂_add]

theorem eval_q41Data (x y : ℂ) :
    bivariateEval x y q41Data =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) Q41Half := by
  have h := congrArg (bivariateEval x y) q41Data_canonical
  rw [eval_qRecordsData] at h
  simpa [Q41Half] using h.symm

theorem eval_r41Data (x y : ℂ) :
    bivariateEval x y r41Data =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) R41Half := by
  have h := congrArg (bivariateEval x y) r41Data_canonical
  rw [eval_rRecordsData] at h
  simpa [R41Half] using h.symm

theorem p41Value_eq_sparseData (x y : ℂ) :
    p41Value x y = bivariateEval x y q41Data ^ 2 -
      x * y * bivariateEval x y r41Data ^ 2 := by
  rw [p41Value, P41_eq_preimage]
  simp only [P41Preimage, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul]
  rw [eval_q41Data, eval_r41Data]
  simp [x41, y41, complexVariable]

end CM163EliminationCertificate
