import Submission.CM163AnalyticV

set_option warningAsError false

noncomputable section

open MvPolynomial

namespace CM163Certificate

open Degree41Analytic Degree41Certificate

/-- Differentiate one record monomial in either canonical variable. -/
def derivativeRecord (axis : Fin 2) : WeberRecord → WeberRecord
  | (i, j, c) => if axis = 0 then
      (i - 1, j, c * (i : Int))
    else (i, j - 1, c * (j : Int))

def derivativeRecords : List (Fin 2) → WeberRecord → WeberRecord
  | [], r => r
  | axis :: axes, r => derivativeRecord axis (derivativeRecords axes r)

def recordPairVec (r : WeberRecord) : PairVec :=
  pairScale r.2.2 (pairMonomial r.1 r.2.1)

def iteratedPDeriv : List (Fin 2) →
    MvPolynomial (Fin 2) Int → MvPolynomial (Fin 2) Int
  | [], p => p
  | axis :: axes, p => MvPolynomial.pderiv axis (iteratedPDeriv axes p)

theorem pderiv_recordMonomial_X (i j : Nat) (c : Int) :
    MvPolynomial.pderiv 0 (recordMonomial (i, j, c)) =
      recordMonomial (i - 1, j, c * (i : Int)) := by
  have hexp : exponentPair i j - Finsupp.single 0 1 =
      exponentPair (i - 1) j := by
    ext k
    fin_cases k <;> simp [exponentPair]
  simp only [recordMonomial, MvPolynomial.pderiv_monomial]
  rw [hexp]
  simp [exponentPair]

theorem pderiv_recordMonomial_Y (i j : Nat) (c : Int) :
    MvPolynomial.pderiv 1 (recordMonomial (i, j, c)) =
      recordMonomial (i, j - 1, c * (j : Int)) := by
  have hexp : exponentPair i j - Finsupp.single 1 1 =
      exponentPair i (j - 1) := by
    ext k
    fin_cases k <;> simp [exponentPair]
  simp only [recordMonomial, MvPolynomial.pderiv_monomial]
  rw [hexp]
  simp [exponentPair]

theorem pderiv_recordMonomial (axis : Fin 2) (r : WeberRecord) :
    MvPolynomial.pderiv axis (recordMonomial r) =
      recordMonomial (derivativeRecord axis r) := by
  rcases r with ⟨i, j, c⟩
  fin_cases axis
  · simpa [derivativeRecord] using pderiv_recordMonomial_X i j c
  · simpa [derivativeRecord] using pderiv_recordMonomial_Y i j c

theorem iteratedPDeriv_zero (axes : List (Fin 2)) :
    iteratedPDeriv axes (0 : MvPolynomial (Fin 2) Int) = 0 := by
  induction axes with
  | nil => rfl
  | cons axis axes ih => simp [iteratedPDeriv, ih]

theorem iteratedPDeriv_recordMonomial (axes : List (Fin 2))
    (r : WeberRecord) :
    iteratedPDeriv axes (recordMonomial r) =
      recordMonomial (derivativeRecords axes r) := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
      rw [iteratedPDeriv, ih, derivativeRecords,
        pderiv_recordMonomial]

theorem eval_recordPairVec {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (r : WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (recordMonomial r) = pairEval x y (recordPairVec r) := by
  rw [eval_recordMonomial_complex, recordPairVec, pairEval_scale,
    pairEval_monomial hy hpair]
  ring

def qRecordDerivativeVec (axes : List (Fin 2))
    (r : WeberRecord) : PairVec :=
  if r.1 % 2 = 0 then
    recordPairVec (derivativeRecords axes (halveEvenRecord r))
  else pairZero

def rRecordDerivativeVec (axes : List (Fin 2))
    (r : WeberRecord) : PairVec :=
  if r.1 % 2 = 0 then pairZero
  else recordPairVec (derivativeRecords axes (halveOddRecordForR r))

theorem eval_iteratedPDeriv_qHalfRecordTerm {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axes : List (Fin 2)) (r : WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (iteratedPDeriv axes (qHalfRecordTerm r)) =
      pairEval x y (qRecordDerivativeVec axes r) := by
  by_cases he : r.1 % 2 = 0
  · simp only [qHalfRecordTerm, qRecordDerivativeVec, ite_eq_left he]
    rw [iteratedPDeriv_recordMonomial, eval_recordPairVec hy hpair]
  · simp [qHalfRecordTerm, qRecordDerivativeVec, he,
      iteratedPDeriv_zero]

theorem eval_iteratedPDeriv_rHalfRecordTerm {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axes : List (Fin 2)) (r : WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (iteratedPDeriv axes (rHalfRecordTerm r)) =
      pairEval x y (rRecordDerivativeVec axes r) := by
  by_cases he : r.1 % 2 = 0
  · simp [rHalfRecordTerm, rRecordDerivativeVec, he,
      iteratedPDeriv_zero]
  · simp only [rHalfRecordTerm, rRecordDerivativeVec, ite_eq_right he]
    rw [iteratedPDeriv_recordMonomial, eval_recordPairVec hy hpair]

def qDerivativeVecOfRecords (axes : List (Fin 2)) :
    List WeberRecord → PairVec
  | [] => pairZero
  | r :: rs => pairAdd (qRecordDerivativeVec axes r)
      (qDerivativeVecOfRecords axes rs)

def rDerivativeVecOfRecords (axes : List (Fin 2)) :
    List WeberRecord → PairVec
  | [] => pairZero
  | r :: rs => pairAdd (rRecordDerivativeVec axes r)
      (rDerivativeVecOfRecords axes rs)

theorem iteratedPDeriv_add (axes : List (Fin 2))
    (p q : MvPolynomial (Fin 2) Int) :
    iteratedPDeriv axes (p + q) =
      iteratedPDeriv axes p + iteratedPDeriv axes q := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
      simp only [iteratedPDeriv, ih]
      exact map_add (MvPolynomial.pderiv axis) _ _

theorem eval_iteratedPDeriv_qHalfPolynomialOfRecords {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axes : List (Fin 2)) (rs : List WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (iteratedPDeriv axes (qHalfPolynomialOfRecords rs)) =
      pairEval x y (qDerivativeVecOfRecords axes rs) := by
  induction rs with
  | nil => simp [qHalfPolynomialOfRecords, qDerivativeVecOfRecords,
      iteratedPDeriv_zero]
  | cons r rs ih =>
      rw [qHalfPolynomialOfRecords, iteratedPDeriv_add,
        MvPolynomial.eval₂_add, qDerivativeVecOfRecords,
        pairEval_add, eval_iteratedPDeriv_qHalfRecordTerm hy hpair, ih]

theorem eval_iteratedPDeriv_rHalfPolynomialOfRecords {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axes : List (Fin 2)) (rs : List WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (iteratedPDeriv axes (rHalfPolynomialOfRecords rs)) =
      pairEval x y (rDerivativeVecOfRecords axes rs) := by
  induction rs with
  | nil => simp [rHalfPolynomialOfRecords, rDerivativeVecOfRecords,
      iteratedPDeriv_zero]
  | cons r rs ih =>
      rw [rHalfPolynomialOfRecords, iteratedPDeriv_add,
        MvPolynomial.eval₂_add, rDerivativeVecOfRecords,
        pairEval_add, eval_iteratedPDeriv_rHalfRecordTerm hy hpair, ih]

def qD (axes : List (Fin 2)) : PairVec :=
  qDerivativeVecOfRecords axes phi41ExpandedRecords

def rD (axes : List (Fin 2)) : PairVec :=
  rDerivativeVecOfRecords axes phi41ExpandedRecords

theorem eval_qD {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axes : List (Fin 2)) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (iteratedPDeriv axes Q41Half) = pairEval x y (qD axes) := by
  exact eval_iteratedPDeriv_qHalfPolynomialOfRecords hy hpair axes _

theorem eval_rD {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axes : List (Fin 2)) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (iteratedPDeriv axes R41Half) = pairEval x y (rD axes) := by
  exact eval_iteratedPDeriv_rHalfPolynomialOfRecords hy hpair axes _

def pairSquare (a : PairVec) : PairVec := pairMul a a

def pairProduct3 (a b c : PairVec) : PairVec := pairMul a (pairMul b c)

def p41PartialXVec : PairVec :=
  pairSub (pairScale 2 (pairMul (qD []) (qD [0])))
    (pairAdd (pairMul pairY (pairSquare (rD [])))
      (pairScale 2 (pairProduct3 (pairMul pairX pairY) (rD []) (rD [0]))))

def p41PartialYVec : PairVec :=
  pairSub (pairScale 2 (pairMul (qD []) (qD [1])))
    (pairAdd (pairMul pairX (pairSquare (rD [])))
      (pairScale 2 (pairProduct3 (pairMul pairX pairY) (rD []) (rD [1]))))

def p41PartialXXVec : PairVec :=
  pairSub
    (pairScale 2 (pairAdd (pairSquare (qD [0]))
      (pairMul (qD []) (qD [0, 0]))))
    (pairAdd
      (pairScale 4 (pairProduct3 pairY (rD []) (rD [0])))
      (pairScale 2 (pairMul (pairMul pairX pairY)
        (pairAdd (pairSquare (rD [0])) (pairMul (rD []) (rD [0, 0]))))))

def p41PartialXYVec : PairVec :=
  pairSub
    (pairScale 2 (pairAdd (pairMul (qD [1]) (qD [0]))
      (pairMul (qD []) (qD [1, 0]))))
    (pairAdd (pairSquare (rD []))
      (pairAdd
        (pairScale 2 (pairProduct3 pairY (rD []) (rD [1])))
        (pairAdd
          (pairScale 2 (pairProduct3 pairX (rD []) (rD [0])))
          (pairScale 2 (pairMul (pairMul pairX pairY)
            (pairAdd (pairMul (rD [1]) (rD [0]))
              (pairMul (rD []) (rD [1, 0]))))))))

def p41PartialYYVec : PairVec :=
  pairSub
    (pairScale 2 (pairAdd (pairSquare (qD [1]))
      (pairMul (qD []) (qD [1, 1]))))
    (pairAdd
      (pairScale 4 (pairProduct3 pairX (rD []) (rD [1])))
      (pairScale 2 (pairMul (pairMul pairX pairY)
        (pairAdd (pairSquare (rD [1])) (pairMul (rD []) (rD [1, 1]))))))

def p41PartialX : MvPolynomial (Fin 2) Int :=
  MvPolynomial.pderiv 0 P41

def p41PartialY : MvPolynomial (Fin 2) Int :=
  MvPolynomial.pderiv 1 P41

def p41PartialXX : MvPolynomial (Fin 2) Int :=
  MvPolynomial.pderiv 0 p41PartialX

def p41PartialXY : MvPolynomial (Fin 2) Int :=
  MvPolynomial.pderiv 1 p41PartialX

def p41PartialYY : MvPolynomial (Fin 2) Int :=
  MvPolynomial.pderiv 1 p41PartialY

end CM163Certificate
