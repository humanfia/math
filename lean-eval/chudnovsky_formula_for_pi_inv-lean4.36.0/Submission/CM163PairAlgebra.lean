import Submission.CM163Radicals

set_option warningAsError false

noncomputable section

open MvPolynomial

namespace CM163Certificate

open Degree41Analytic Degree41Certificate

/-- Coordinates in `ℤ[Y] / (Y³ - 4Y² + 28Y + 2)`. -/
structure CubicVec where
  c0 : Int
  c1 : Int
  c2 : Int
deriving DecidableEq, Repr

def cubicZero : CubicVec := ⟨0, 0, 0⟩
def cubicOne : CubicVec := ⟨1, 0, 0⟩
def cubicY : CubicVec := ⟨0, 1, 0⟩

def cubicAdd (a b : CubicVec) : CubicVec :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩

def cubicNeg (a : CubicVec) : CubicVec := ⟨-a.c0, -a.c1, -a.c2⟩

def cubicSub (a b : CubicVec) : CubicVec := cubicAdd a (cubicNeg b)

def cubicScale (n : Int) (a : CubicVec) : CubicVec :=
  ⟨n * a.c0, n * a.c1, n * a.c2⟩

/-- Multiplication after reducing `Y³ = 4Y² - 28Y - 2` and
`Y⁴ = -12Y² - 114Y - 8`. -/
def cubicMul (a b : CubicVec) : CubicVec :=
  let r3 := a.c1 * b.c2 + a.c2 * b.c1
  let r4 := a.c2 * b.c2
  ⟨a.c0 * b.c0 - 2 * r3 - 8 * r4,
    a.c0 * b.c1 + a.c1 * b.c0 - 28 * r3 - 114 * r4,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 4 * r3 - 12 * r4⟩

def cubicEval (y : ℂ) (a : CubicVec) : ℂ :=
  a.c0 + a.c1 * y + a.c2 * y ^ 2

@[simp] theorem cubicEval_zero (y : ℂ) : cubicEval y cubicZero = 0 := by
  simp [cubicEval, cubicZero]

@[simp] theorem cubicEval_one (y : ℂ) : cubicEval y cubicOne = 1 := by
  simp [cubicEval, cubicOne]

@[simp] theorem cubicEval_Y (y : ℂ) : cubicEval y cubicY = y := by
  simp [cubicEval, cubicY]

theorem cubicEval_add (y : ℂ) (a b : CubicVec) :
    cubicEval y (cubicAdd a b) = cubicEval y a + cubicEval y b := by
  simp [cubicEval, cubicAdd]
  ring

theorem cubicEval_neg (y : ℂ) (a : CubicVec) :
    cubicEval y (cubicNeg a) = -cubicEval y a := by
  simp [cubicEval, cubicNeg]
  ring

theorem cubicEval_sub (y : ℂ) (a b : CubicVec) :
    cubicEval y (cubicSub a b) = cubicEval y a - cubicEval y b := by
  rw [cubicSub, cubicEval_add, cubicEval_neg]
  ring

theorem cubicEval_scale (y : ℂ) (n : Int) (a : CubicVec) :
    cubicEval y (cubicScale n a) = (n : ℂ) * cubicEval y a := by
  simp [cubicEval, cubicScale]
  ring

theorem cubicEval_mul {y : ℂ} (hy : guilleraCubic y = 0)
    (a b : CubicVec) :
    cubicEval y (cubicMul a b) = cubicEval y a * cubicEval y b := by
  have hy3 : y ^ 3 = 4 * y ^ 2 - 28 * y - 2 := by
    unfold guilleraCubic at hy
    linear_combination hy
  have hy4 : y ^ 4 = -12 * y ^ 2 - 114 * y - 8 := by
    calc
      y ^ 4 = y * y ^ 3 := by ring
      _ = y * (4 * y ^ 2 - 28 * y - 2) := by rw [hy3]
      _ = 4 * y ^ 3 - 28 * y ^ 2 - 2 * y := by ring
      _ = -12 * y ^ 2 - 114 * y - 8 := by rw [hy3]; ring
  simp only [cubicMul, cubicEval]
  push_cast
  ring_nf
  rw [hy3, hy4]
  ring

/-- Coordinates `F(Y) + X G(Y)` in the six-dimensional quotient by the
cubic in `Y` and the symmetric pair relation. -/
structure PairVec where
  base : CubicVec
  linear : CubicVec
deriving DecidableEq, Repr

def pairZero : PairVec := ⟨cubicZero, cubicZero⟩
def pairOne : PairVec := ⟨cubicOne, cubicZero⟩
def pairX : PairVec := ⟨cubicZero, cubicOne⟩
def pairY : PairVec := ⟨cubicY, cubicZero⟩

def pairAdd (a b : PairVec) : PairVec :=
  ⟨cubicAdd a.base b.base, cubicAdd a.linear b.linear⟩

def pairNeg (a : PairVec) : PairVec :=
  ⟨cubicNeg a.base, cubicNeg a.linear⟩

def pairSub (a b : PairVec) : PairVec := pairAdd a (pairNeg b)

def pairScale (n : Int) (a : PairVec) : PairVec :=
  ⟨cubicScale n a.base, cubicScale n a.linear⟩

def pairBaseCorrection : CubicVec := ⟨-28, 4, -1⟩
def pairLinearCorrection : CubicVec := ⟨4, -1, 0⟩

/-- Multiplication using
`X² = (-Y² + 4Y - 28) + X(4 - Y)`. -/
def pairMul (a b : PairVec) : PairVec :=
  let ll := cubicMul a.linear b.linear
  ⟨cubicAdd (cubicMul a.base b.base)
      (cubicMul pairBaseCorrection ll),
    cubicAdd (cubicAdd (cubicMul a.base b.linear)
      (cubicMul a.linear b.base))
      (cubicMul pairLinearCorrection ll)⟩

def pairEval (x y : ℂ) (a : PairVec) : ℂ :=
  cubicEval y a.base + x * cubicEval y a.linear

@[simp] theorem pairEval_zero (x y : ℂ) : pairEval x y pairZero = 0 := by
  simp [pairEval, pairZero]

@[simp] theorem pairEval_one (x y : ℂ) : pairEval x y pairOne = 1 := by
  simp [pairEval, pairOne]

@[simp] theorem pairEval_X (x y : ℂ) : pairEval x y pairX = x := by
  simp [pairEval, pairX]

@[simp] theorem pairEval_Y (x y : ℂ) : pairEval x y pairY = y := by
  simp [pairEval, pairY]

theorem pairEval_add (x y : ℂ) (a b : PairVec) :
    pairEval x y (pairAdd a b) = pairEval x y a + pairEval x y b := by
  simp only [pairEval, pairAdd, cubicEval_add]
  ring

theorem pairEval_neg (x y : ℂ) (a : PairVec) :
    pairEval x y (pairNeg a) = -pairEval x y a := by
  simp only [pairEval, pairNeg, cubicEval_neg]
  ring

theorem pairEval_sub (x y : ℂ) (a b : PairVec) :
    pairEval x y (pairSub a b) = pairEval x y a - pairEval x y b := by
  rw [pairSub, pairEval_add, pairEval_neg]
  ring

theorem pairEval_scale (x y : ℂ) (n : Int) (a : PairVec) :
    pairEval x y (pairScale n a) = (n : ℂ) * pairEval x y a := by
  simp only [pairEval, pairScale, cubicEval_scale]
  ring

theorem pairEval_mul {x y : ℂ} (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (a b : PairVec) :
    pairEval x y (pairMul a b) = pairEval x y a * pairEval x y b := by
  have hx2 : x ^ 2 = -x * y + 4 * x - y ^ 2 + 4 * y - 28 := by
    linear_combination hpair
  simp only [pairMul, pairEval, cubicEval_add, cubicEval_mul hy]
  simp only [pairBaseCorrection, pairLinearCorrection, cubicEval]
  push_cast
  ring_nf
  rw [hx2]
  ring

def pairPow (a : PairVec) : Nat → PairVec
  | 0 => pairOne
  | n + 1 => pairMul (pairPow a n) a

theorem pairEval_pow {x y : ℂ} (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (a : PairVec) (n : Nat) :
    pairEval x y (pairPow a n) = pairEval x y a ^ n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih =>
      rw [pairPow, pairEval_mul hy hpair, ih]
      exact (pow_succ _ _).symm

def pairMonomial (i j : Nat) : PairVec :=
  pairMul (pairPow pairX i) (pairPow pairY j)

theorem pairEval_monomial {x y : ℂ} (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (i j : Nat) :
    pairEval x y (pairMonomial i j) = x ^ i * y ^ j := by
  rw [pairMonomial, pairEval_mul hy hpair,
    pairEval_pow hy hpair, pairEval_pow hy hpair]
  simp

def qRecordVec (r : WeberRecord) : PairVec :=
  if r.1 % 2 = 0 then
    pairScale r.2.2 (pairMonomial (r.1 / 2) (r.2.1 / 2))
  else pairZero

def rRecordVec (r : WeberRecord) : PairVec :=
  if r.1 % 2 = 0 then pairZero
  else pairScale (-r.2.2)
    (pairMonomial ((r.1 - 1) / 2) ((r.2.1 - 1) / 2))

def qVecOfRecords : List WeberRecord → PairVec
  | [] => pairZero
  | r :: rs => pairAdd (qRecordVec r) (qVecOfRecords rs)

def rVecOfRecords : List WeberRecord → PairVec
  | [] => pairZero
  | r :: rs => pairAdd (rRecordVec r) (rVecOfRecords rs)

def q41PairVec : PairVec := qVecOfRecords phi41ExpandedRecords
def r41PairVec : PairVec := rVecOfRecords phi41ExpandedRecords

def p41PairVec : PairVec :=
  pairSub (pairMul q41PairVec q41PairVec)
    (pairMul (pairMul pairX pairY) (pairMul r41PairVec r41PairVec))

/-- The complete 73-record modular polynomial reduces to zero in the
six-dimensional CM quotient.  This is deliberately a kernel decision. -/
theorem p41PairVec_eq_zero : p41PairVec = pairZero := by
  decide +kernel

theorem eval_recordMonomial_complex (x y : ℂ) (r : WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (recordMonomial r) = (r.2.2 : ℂ) * x ^ r.1 * y ^ r.2.1 := by
  simp [recordMonomial, exponentPair, complexVariable,
    Finsupp.prod_add_index, pow_add]
  ring

theorem eval_qHalfRecordTerm {x y : ℂ} (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (r : WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (qHalfRecordTerm r) = pairEval x y (qRecordVec r) := by
  by_cases he : r.1 % 2 = 0
  · simp only [qHalfRecordTerm, qRecordVec, ite_eq_left he,
      eval_recordMonomial_complex, halveEvenRecord,
      pairEval_scale, pairEval_monomial hy hpair]
    ring
  · simp [qHalfRecordTerm, qRecordVec, he]

theorem eval_rHalfRecordTerm {x y : ℂ} (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (r : WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (rHalfRecordTerm r) = pairEval x y (rRecordVec r) := by
  by_cases he : r.1 % 2 = 0
  · simp [rHalfRecordTerm, rRecordVec, he]
  · simp only [rHalfRecordTerm, rRecordVec, ite_eq_right he,
      eval_recordMonomial_complex, halveOddRecordForR,
      pairEval_scale, pairEval_monomial hy hpair]
    push_cast
    ring

theorem eval_qHalfPolynomialOfRecords {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (rs : List WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (qHalfPolynomialOfRecords rs) = pairEval x y (qVecOfRecords rs) := by
  induction rs with
  | nil => simp [qHalfPolynomialOfRecords, qVecOfRecords]
  | cons r rs ih =>
      rw [qHalfPolynomialOfRecords, qVecOfRecords, MvPolynomial.eval₂_add,
        eval_qHalfRecordTerm hy hpair, ih, pairEval_add]

theorem eval_rHalfPolynomialOfRecords {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (rs : List WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (rHalfPolynomialOfRecords rs) = pairEval x y (rVecOfRecords rs) := by
  induction rs with
  | nil => simp [rHalfPolynomialOfRecords, rVecOfRecords]
  | cons r rs ih =>
      rw [rHalfPolynomialOfRecords, rVecOfRecords, MvPolynomial.eval₂_add,
        eval_rHalfRecordTerm hy hpair, ih, pairEval_add]

theorem p41Value_eq_zero_of_cubic_pair {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    p41Value x y = 0 := by
  rw [p41Value, P41_eq_preimage]
  simp only [P41Preimage, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul]
  rw [show MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        Q41Half = pairEval x y q41PairVec by
      exact eval_qHalfPolynomialOfRecords hy hpair phi41ExpandedRecords]
  rw [show MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        R41Half = pairEval x y r41PairVec by
      exact eval_rHalfPolynomialOfRecords hy hpair phi41ExpandedRecords]
  simp only [x41, y41, MvPolynomial.eval₂_X, complexVariable]
  have hp := congrArg (pairEval x y) p41PairVec_eq_zero
  simpa [p41PairVec, pairEval_sub, pairEval_mul hy hpair, pow_two] using hp

theorem p41Value_guillera_radicals :
    p41Value (guilleraURadical : ℂ) guilleraVRadical = 0 := by
  exact p41Value_eq_zero_of_cubic_pair guilleraVRadical_cubic
    guilleraRadical_pair_relation

end CM163Certificate
