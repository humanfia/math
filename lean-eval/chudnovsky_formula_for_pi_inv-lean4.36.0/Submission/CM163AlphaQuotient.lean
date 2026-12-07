import Submission.CM163Multiplier

set_option warningAsError false

noncomputable section

namespace CM163Certificate

/-- Rational coordinates for the same cubic quotient used by `PairVec`. -/
structure QCubicVec where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
deriving DecidableEq, Repr

def qCubicZero : QCubicVec := ⟨0, 0, 0⟩
def qCubicOne : QCubicVec := ⟨1, 0, 0⟩

def qCubicAdd (a b : QCubicVec) : QCubicVec :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩

def qCubicNeg (a : QCubicVec) : QCubicVec := ⟨-a.c0, -a.c1, -a.c2⟩
def qCubicSub (a b : QCubicVec) : QCubicVec := qCubicAdd a (qCubicNeg b)

def qCubicScale (q : ℚ) (a : QCubicVec) : QCubicVec :=
  ⟨q * a.c0, q * a.c1, q * a.c2⟩

def qCubicMul (a b : QCubicVec) : QCubicVec :=
  let r3 := a.c1 * b.c2 + a.c2 * b.c1
  let r4 := a.c2 * b.c2
  ⟨a.c0 * b.c0 - 2 * r3 - 8 * r4,
    a.c0 * b.c1 + a.c1 * b.c0 - 28 * r3 - 114 * r4,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 4 * r3 - 12 * r4⟩

def qCubicEval (y : ℂ) (a : QCubicVec) : ℂ :=
  a.c0 + a.c1 * y + a.c2 * y ^ 2

theorem qCubicEval_add (y : ℂ) (a b : QCubicVec) :
    qCubicEval y (qCubicAdd a b) = qCubicEval y a + qCubicEval y b := by
  simp [qCubicEval, qCubicAdd]
  ring

theorem qCubicEval_neg (y : ℂ) (a : QCubicVec) :
    qCubicEval y (qCubicNeg a) = -qCubicEval y a := by
  simp [qCubicEval, qCubicNeg]
  ring

theorem qCubicEval_sub (y : ℂ) (a b : QCubicVec) :
    qCubicEval y (qCubicSub a b) = qCubicEval y a - qCubicEval y b := by
  rw [qCubicSub, qCubicEval_add, qCubicEval_neg]
  ring

theorem qCubicEval_scale (y : ℂ) (q : ℚ) (a : QCubicVec) :
    qCubicEval y (qCubicScale q a) = (q : ℂ) * qCubicEval y a := by
  simp [qCubicEval, qCubicScale]
  ring

theorem qCubicEval_mul {y : ℂ} (hy : guilleraCubic y = 0)
    (a b : QCubicVec) :
    qCubicEval y (qCubicMul a b) = qCubicEval y a * qCubicEval y b := by
  have hy3 : y ^ 3 = 4 * y ^ 2 - 28 * y - 2 := by
    unfold guilleraCubic at hy
    linear_combination hy
  have hy4 : y ^ 4 = -12 * y ^ 2 - 114 * y - 8 := by
    calc
      y ^ 4 = y * y ^ 3 := by ring
      _ = y * (4 * y ^ 2 - 28 * y - 2) := by rw [hy3]
      _ = 4 * y ^ 3 - 28 * y ^ 2 - 2 * y := by ring
      _ = -12 * y ^ 2 - 114 * y - 8 := by rw [hy3]; ring
  simp only [qCubicMul, qCubicEval]
  push_cast
  ring_nf
  rw [hy3, hy4]
  ring

structure QPairVec where
  base : QCubicVec
  linear : QCubicVec
deriving DecidableEq, Repr

def qPairZero : QPairVec := ⟨qCubicZero, qCubicZero⟩
def qPairOne : QPairVec := ⟨qCubicOne, qCubicZero⟩
def qPairAdd (a b : QPairVec) : QPairVec :=
  ⟨qCubicAdd a.base b.base, qCubicAdd a.linear b.linear⟩
def qPairNeg (a : QPairVec) : QPairVec :=
  ⟨qCubicNeg a.base, qCubicNeg a.linear⟩
def qPairSub (a b : QPairVec) : QPairVec := qPairAdd a (qPairNeg b)
def qPairScale (q : ℚ) (a : QPairVec) : QPairVec :=
  ⟨qCubicScale q a.base, qCubicScale q a.linear⟩

def qPairBaseCorrection : QCubicVec := ⟨-28, 4, -1⟩
def qPairLinearCorrection : QCubicVec := ⟨4, -1, 0⟩

def qPairMul (a b : QPairVec) : QPairVec :=
  let ll := qCubicMul a.linear b.linear
  ⟨qCubicAdd (qCubicMul a.base b.base)
      (qCubicMul qPairBaseCorrection ll),
    qCubicAdd (qCubicAdd (qCubicMul a.base b.linear)
      (qCubicMul a.linear b.base))
      (qCubicMul qPairLinearCorrection ll)⟩

def qPairEval (x y : ℂ) (a : QPairVec) : ℂ :=
  qCubicEval y a.base + x * qCubicEval y a.linear

theorem qPairEval_add (x y : ℂ) (a b : QPairVec) :
    qPairEval x y (qPairAdd a b) = qPairEval x y a + qPairEval x y b := by
  simp only [qPairEval, qPairAdd, qCubicEval_add]
  ring

theorem qPairEval_neg (x y : ℂ) (a : QPairVec) :
    qPairEval x y (qPairNeg a) = -qPairEval x y a := by
  simp only [qPairEval, qPairNeg, qCubicEval_neg]
  ring

theorem qPairEval_sub (x y : ℂ) (a b : QPairVec) :
    qPairEval x y (qPairSub a b) = qPairEval x y a - qPairEval x y b := by
  rw [qPairSub, qPairEval_add, qPairEval_neg]
  ring

theorem qPairEval_scale (x y : ℂ) (q : ℚ) (a : QPairVec) :
    qPairEval x y (qPairScale q a) = (q : ℂ) * qPairEval x y a := by
  simp only [qPairEval, qPairScale, qCubicEval_scale]
  ring

theorem qPairEval_mul {x y : ℂ} (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (a b : QPairVec) :
    qPairEval x y (qPairMul a b) = qPairEval x y a * qPairEval x y b := by
  have hx2 : x ^ 2 = -x * y + 4 * x - y ^ 2 + 4 * y - 28 := by
    linear_combination hpair
  simp only [qPairMul, qPairEval, qCubicEval_add, qCubicEval_mul hy]
  simp only [qPairBaseCorrection, qPairLinearCorrection, qCubicEval]
  push_cast
  ring_nf
  rw [hx2]
  ring

def pairVecToQ (a : PairVec) (den : Int) : QPairVec :=
  ⟨⟨(a.base.c0 : ℚ) / den, (a.base.c1 : ℚ) / den,
      (a.base.c2 : ℚ) / den⟩,
    ⟨(a.linear.c0 : ℚ) / den, (a.linear.c1 : ℚ) / den,
      (a.linear.c2 : ℚ) / den⟩⟩

theorem qPairEval_pairVecToQ (x y : ℂ) (a : PairVec) (den : Int) :
    qPairEval x y (pairVecToQ a den) = pairFractionEval x y a den := by
  simp [qPairEval, qCubicEval, pairVecToQ, pairFractionEval,
    pairEval, cubicEval]
  by_cases hd : (den : ℂ) = 0
  · simp [hd]
  · field_simp [hd]

/-- Coordinates `A+B*alpha` with `alpha^2=alpha-k`. -/
structure AlphaQVec where
  base : QPairVec
  linear : QPairVec
deriving DecidableEq, Repr

def alphaK : ℚ := -(1 : ℚ) / (4 * 53360 ^ 3)
def alphaQZero : AlphaQVec := ⟨qPairZero, qPairZero⟩
def alphaQOne : AlphaQVec := ⟨qPairOne, qPairZero⟩
def alphaQVar : AlphaQVec := ⟨qPairZero, qPairOne⟩
def alphaQOfPair (a : QPairVec) : AlphaQVec := ⟨a, qPairZero⟩
def alphaQAdd (a b : AlphaQVec) : AlphaQVec :=
  ⟨qPairAdd a.base b.base, qPairAdd a.linear b.linear⟩
def alphaQNeg (a : AlphaQVec) : AlphaQVec :=
  ⟨qPairNeg a.base, qPairNeg a.linear⟩
def alphaQSub (a b : AlphaQVec) : AlphaQVec := alphaQAdd a (alphaQNeg b)
def alphaQScale (q : ℚ) (a : AlphaQVec) : AlphaQVec :=
  ⟨qPairScale q a.base, qPairScale q a.linear⟩

def alphaQMul (a b : AlphaQVec) : AlphaQVec :=
  let ll := qPairMul a.linear b.linear
  ⟨qPairSub (qPairMul a.base b.base) (qPairScale alphaK ll),
    qPairAdd (qPairAdd (qPairMul a.base b.linear)
      (qPairMul a.linear b.base)) ll⟩

def alphaQEval (x y alpha : ℂ) (a : AlphaQVec) : ℂ :=
  qPairEval x y a.base + alpha * qPairEval x y a.linear

theorem alphaQEval_add (x y alpha : ℂ) (a b : AlphaQVec) :
    alphaQEval x y alpha (alphaQAdd a b) =
      alphaQEval x y alpha a + alphaQEval x y alpha b := by
  simp only [alphaQEval, alphaQAdd, qPairEval_add]
  ring

theorem alphaQEval_neg (x y alpha : ℂ) (a : AlphaQVec) :
    alphaQEval x y alpha (alphaQNeg a) = -alphaQEval x y alpha a := by
  simp only [alphaQEval, alphaQNeg, qPairEval_neg]
  ring

theorem alphaQEval_sub (x y alpha : ℂ) (a b : AlphaQVec) :
    alphaQEval x y alpha (alphaQSub a b) =
      alphaQEval x y alpha a - alphaQEval x y alpha b := by
  rw [alphaQSub, alphaQEval_add, alphaQEval_neg]
  ring

theorem alphaQEval_scale (x y alpha : ℂ) (q : ℚ) (a : AlphaQVec) :
    alphaQEval x y alpha (alphaQScale q a) =
      (q : ℂ) * alphaQEval x y alpha a := by
  simp only [alphaQEval, alphaQScale, qPairEval_scale]
  ring

theorem alphaQEval_mul {x y alpha : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (halpha : alpha ^ 2 - alpha + (alphaK : ℂ) = 0)
    (a b : AlphaQVec) :
    alphaQEval x y alpha (alphaQMul a b) =
      alphaQEval x y alpha a * alphaQEval x y alpha b := by
  have ha2 : alpha ^ 2 = alpha - (alphaK : ℂ) := by
    linear_combination halpha
  simp only [alphaQMul, alphaQEval, qPairEval_sub, qPairEval_scale,
    qPairEval_add, qPairEval_mul hy hpair]
  ring_nf
  rw [ha2]
  ring

def alphaDeltaVec : AlphaQVec :=
  alphaQSub alphaQOne (alphaQScale 2 alphaQVar)

def alphaDeltaInverseVec : AlphaQVec :=
  alphaQScale ((1 - 4 * alphaK)⁻¹) alphaDeltaVec

def wPrimeQ : QPairVec := pairVecToQ wPrimeNumerator wPrimeDenominator
def wSecondQ : QPairVec := pairVecToQ wSecondNumerator wSecondDenominator
def yPrimeQ : QPairVec := pairVecToQ yPrimeNumerator yPrimeDenominator
def ySecondQ : QPairVec := pairVecToQ ySecondNumerator ySecondDenominator
def multiplierPrimeFactorQ : QPairVec :=
  pairVecToQ multiplierPrimeFactorNumerator multiplierPrimeFactorDenominator

def alphaPrimeQ : AlphaQVec :=
  alphaQScale 432 (alphaQMul (alphaQOfPair wPrimeQ) alphaDeltaInverseVec)

def betaPrimeQ : AlphaQVec :=
  alphaQScale (-432) (alphaQMul (alphaQOfPair yPrimeQ) alphaDeltaInverseVec)

def alphaSecondQ : AlphaQVec :=
  alphaQMul
    (alphaQAdd (alphaQScale 2 (alphaQMul alphaPrimeQ alphaPrimeQ))
      (alphaQScale 432 (alphaQOfPair wSecondQ)))
    alphaDeltaInverseVec

def betaSecondQ : AlphaQVec :=
  alphaQNeg (alphaQMul
    (alphaQAdd (alphaQScale 2 (alphaQMul betaPrimeQ betaPrimeQ))
      (alphaQScale 432 (alphaQOfPair ySecondQ)))
    alphaDeltaInverseVec)

def multiplierLogFactorQ : AlphaQVec :=
  alphaQMul alphaDeltaVec (alphaQOfPair multiplierPrimeFactorQ)

def multiplierFormulaClearedLeft : AlphaQVec :=
  alphaQScale (2 * alphaK)
    (alphaQMul (alphaQMul (alphaQMul alphaPrimeQ alphaPrimeQ)
      betaPrimeQ) multiplierLogFactorQ)

def multiplierFormulaClearedRight : AlphaQVec :=
  alphaQAdd
    (alphaQScale alphaK
      (alphaQSub (alphaQMul alphaSecondQ betaPrimeQ)
        (alphaQMul betaSecondQ alphaPrimeQ)))
    (alphaQMul
      (alphaQMul
        (alphaQMul (alphaQAdd alphaPrimeQ betaPrimeQ)
          (alphaQSub (alphaQScale 2 alphaQVar) alphaQOne))
        alphaPrimeQ) betaPrimeQ)

/-- Kernel certificate for Guillera's full second-derivative multiplier
formula after clearing `2*k*alpha'^2*beta'`. -/
theorem multiplierFormulaCleared_kernel :
    multiplierFormulaClearedLeft = multiplierFormulaClearedRight := by
  decide +kernel

end CM163Certificate
