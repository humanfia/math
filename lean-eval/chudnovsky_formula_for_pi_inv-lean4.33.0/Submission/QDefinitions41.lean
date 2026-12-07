import Submission.QPowerData41_42
import Submission.QFinalComputeData41
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

abbrev TruncatedSeries := Array Int

def tsGet (a : TruncatedSeries) (i : Nat) : Int := a[i]!

def tsZero (n : Nat) : TruncatedSeries := Array.replicate n 0

def tsOne (n : Nat) : TruncatedSeries :=
  Array.ofFn fun i : Fin n => if i.1 = 0 then 1 else 0

def tsAdd (n : Nat) (a b : TruncatedSeries) : TruncatedSeries :=
  Array.ofFn fun i : Fin n => tsGet a i + tsGet b i

def tsScale (n : Nat) (c : Int) (a : TruncatedSeries) : TruncatedSeries :=
  Array.ofFn fun i : Fin n => c * tsGet a i

def tsShift (n s : Nat) (a : TruncatedSeries) : TruncatedSeries :=
  Array.ofFn fun i : Fin n => if s ≤ i.1 then tsGet a (i.1 - s) else 0

def tsExpand (n p : Nat) (a : TruncatedSeries) : TruncatedSeries :=
  Array.ofFn fun i : Fin n => if p ∣ i.1 then tsGet a (i.1 / p) else 0

def tsMul (n : Nat) (a b : TruncatedSeries) : TruncatedSeries :=
  Array.ofFn fun i : Fin n =>
    (Array.range (i.1 + 1)).foldl
      (fun s k => s + tsGet a k * tsGet b (i.1 - k)) 0

/-- Multiplication by `a(q^p)`, retaining only the potentially nonzero terms. -/
def tsMulExpand (n p : Nat) (a b : TruncatedSeries) : TruncatedSeries :=
  Array.ofFn fun i : Fin n =>
    (Array.range (i.1 / p + 1)).foldl
      (fun s k => s + tsGet a (i.1 - p * k) * tsGet b k) 0

/-- A shifted sparse product, avoiding coefficients discarded by the shift. -/
def tsShiftMulExpand (n shift p : Nat) (a b : TruncatedSeries) : TruncatedSeries :=
  Array.ofFn fun i : Fin n =>
    if shift ≤ i.1 then
      (Array.range ((i.1 - shift) / p + 1)).foldl
        (fun s k => s + tsGet a (i.1 - shift - p * k) * tsGet b k) 0
    else 0

@[simp] lemma tsGet_zero {n i : Nat} (hi : i < n) :
    tsGet (tsZero n) i = 0 := by
  simp [tsGet, tsZero, hi]

@[simp] lemma tsGet_add {n i : Nat} (a b : TruncatedSeries) (hi : i < n) :
    tsGet (tsAdd n a b) i = tsGet a i + tsGet b i := by
  simp [tsGet, tsAdd, hi]

@[simp] lemma tsGet_scale {n i : Nat} (c : Int) (a : TruncatedSeries) (hi : i < n) :
    tsGet (tsScale n c a) i = c * tsGet a i := by
  simp [tsGet, tsScale, hi]

@[simp] lemma tsGet_shift {n s i : Nat} (a : TruncatedSeries) (hi : i < n) :
    tsGet (tsShift n s a) i = if s ≤ i then tsGet a (i - s) else 0 := by
  simp [tsGet, tsShift, hi]

@[simp] lemma tsGet_expand {n p i : Nat} (a : TruncatedSeries) (hi : i < n) :
    tsGet (tsExpand n p a) i = if p ∣ i then tsGet a (i / p) else 0 := by
  simp [tsGet, tsExpand, hi]

@[simp] lemma tsGet_mul {n i : Nat} (a b : TruncatedSeries) (hi : i < n) :
    tsGet (tsMul n a b) i =
      (Array.range (i + 1)).foldl
        (fun s k => s + tsGet a k * tsGet b (i - k)) 0 := by
  simp [tsGet, tsMul, hi]

@[simp] lemma tsGet_mulExpand {n p i : Nat} (a b : TruncatedSeries) (hi : i < n) :
    tsGet (tsMulExpand n p a b) i =
      (Array.range (i / p + 1)).foldl
        (fun s k => s + tsGet a (i - p * k) * tsGet b k) 0 := by
  simp [tsGet, tsMulExpand, hi]

@[simp] lemma tsGet_shiftMulExpand {n shift p i : Nat} (a b : TruncatedSeries)
    (hi : i < n) :
    tsGet (tsShiftMulExpand n shift p a b) i =
      if shift ≤ i then
        (Array.range ((i - shift) / p + 1)).foldl
          (fun s k => s + tsGet a (i - shift - p * k) * tsGet b k) 0
      else 0 := by
  simp [tsGet, tsShiftMulExpand, hi]

lemma tsShiftMulExpand_eq (n shift p : Nat) (a b : TruncatedSeries) :
    tsShiftMulExpand n shift p a b =
      tsShift n shift (tsMulExpand n p a b) := by
  apply Array.ext
  · simp [tsShiftMulExpand, tsShift]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [tsShiftMulExpand] using hi₁
    by_cases hs : shift ≤ i
    · have his : i - shift < n := by omega
      simp [tsShiftMulExpand, tsShift, tsMulExpand, tsGet, his, hs]
    · simp [tsShiftMulExpand, tsShift, tsGet, hs]

def tsPowers (n maxPow : Nat) (a : TruncatedSeries) : Array TruncatedSeries :=
  (Array.range maxPow).foldl
    (fun powers _ => powers.push (tsMul n powers.back! a)) #[tsOne n]

def e4Series (n : Nat) : TruncatedSeries :=
  Array.ofFn fun i : Fin n =>
    if i.1 = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 i.1 : Int)

def e6Series (n : Nat) : TruncatedSeries :=
  Array.ofFn fun i : Fin n =>
    if i.1 = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 i.1 : Int)

def deltaUnitSeries (n : Nat) : TruncatedSeries :=
  let e4 := e4Series (n + 1)
  let e6 := e6Series (n + 1)
  let numerator := tsAdd (n + 1)
    (tsMul (n + 1) (tsMul (n + 1) e4 e4) e4)
    (tsScale (n + 1) (-1) (tsMul (n + 1) e6 e6))
  Array.ofFn fun i : Fin n => tsGet numerator (i.1 + 1) / 1728

def tsOfNatDigits (n : Nat) (digits : List Nat) : TruncatedSeries :=
  Array.ofFn fun i : Fin n => (digits.getD i.1 0 : Int)

structure PowerDigitsCertificate where
  digits : List Nat
  length_eq : digits.length = 1765
  digits_lt : ∀ x ∈ digits, x < 10 ^ 1467

def powerCertificate0 : PowerDigitsCertificate :=
  ⟨1 :: List.replicate 1764 0, by simp, by
    intro x hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> norm_num⟩

instance : Inhabited PowerDigitsCertificate :=
  ⟨powerCertificate0⟩

def powerCertificate1 : PowerDigitsCertificate :=
  ⟨powerDigits1, powerDigits1_length, fun x hx =>
    (powerDigits1_lt x hx).trans_le (by norm_num [powerBound1])⟩
def powerCertificate2 : PowerDigitsCertificate :=
  ⟨powerDigits2, powerDigits2_length, fun x hx =>
    (powerDigits2_lt x hx).trans_le (by norm_num [powerBound2])⟩
def powerCertificate3 : PowerDigitsCertificate :=
  ⟨powerDigits3, powerDigits3_length, fun x hx =>
    (powerDigits3_lt x hx).trans_le (by norm_num [powerBound3])⟩
def powerCertificate4 : PowerDigitsCertificate :=
  ⟨powerDigits4, powerDigits4_length, fun x hx =>
    (powerDigits4_lt x hx).trans_le (by norm_num [powerBound4])⟩
def powerCertificate5 : PowerDigitsCertificate :=
  ⟨powerDigits5, powerDigits5_length, fun x hx =>
    (powerDigits5_lt x hx).trans_le (by norm_num [powerBound5])⟩
def powerCertificate6 : PowerDigitsCertificate :=
  ⟨powerDigits6, powerDigits6_length, fun x hx =>
    (powerDigits6_lt x hx).trans_le (by norm_num [powerBound6])⟩
def powerCertificate7 : PowerDigitsCertificate :=
  ⟨powerDigits7, powerDigits7_length, fun x hx =>
    (powerDigits7_lt x hx).trans_le (by norm_num [powerBound7])⟩
def powerCertificate8 : PowerDigitsCertificate :=
  ⟨powerDigits8, powerDigits8_length, fun x hx =>
    (powerDigits8_lt x hx).trans_le (by norm_num [powerBound8])⟩
def powerCertificate9 : PowerDigitsCertificate :=
  ⟨powerDigits9, powerDigits9_length, fun x hx =>
    (powerDigits9_lt x hx).trans_le (by norm_num [powerBound9])⟩
def powerCertificate10 : PowerDigitsCertificate :=
  ⟨powerDigits10, powerDigits10_length, fun x hx =>
    (powerDigits10_lt x hx).trans_le (by norm_num [powerBound10])⟩
def powerCertificate11 : PowerDigitsCertificate :=
  ⟨powerDigits11, powerDigits11_length, fun x hx =>
    (powerDigits11_lt x hx).trans_le (by norm_num [powerBound11])⟩
def powerCertificate12 : PowerDigitsCertificate :=
  ⟨powerDigits12, powerDigits12_length, fun x hx =>
    (powerDigits12_lt x hx).trans_le (by norm_num [powerBound12])⟩
def powerCertificate13 : PowerDigitsCertificate :=
  ⟨powerDigits13, powerDigits13_length, fun x hx =>
    (powerDigits13_lt x hx).trans_le (by norm_num [powerBound13])⟩
def powerCertificate14 : PowerDigitsCertificate :=
  ⟨powerDigits14, powerDigits14_length, fun x hx =>
    (powerDigits14_lt x hx).trans_le (by norm_num [powerBound14])⟩
def powerCertificate15 : PowerDigitsCertificate :=
  ⟨powerDigits15, powerDigits15_length, fun x hx =>
    (powerDigits15_lt x hx).trans_le (by norm_num [powerBound15])⟩
def powerCertificate16 : PowerDigitsCertificate :=
  ⟨powerDigits16, powerDigits16_length, fun x hx =>
    (powerDigits16_lt x hx).trans_le (by norm_num [powerBound16])⟩
def powerCertificate17 : PowerDigitsCertificate :=
  ⟨powerDigits17, powerDigits17_length, fun x hx =>
    (powerDigits17_lt x hx).trans_le (by norm_num [powerBound17])⟩
def powerCertificate18 : PowerDigitsCertificate :=
  ⟨powerDigits18, powerDigits18_length, fun x hx =>
    (powerDigits18_lt x hx).trans_le (by norm_num [powerBound18])⟩
def powerCertificate19 : PowerDigitsCertificate :=
  ⟨powerDigits19, powerDigits19_length, fun x hx =>
    (powerDigits19_lt x hx).trans_le (by norm_num [powerBound19])⟩
def powerCertificate20 : PowerDigitsCertificate :=
  ⟨powerDigits20, powerDigits20_length, fun x hx =>
    (powerDigits20_lt x hx).trans_le (by norm_num [powerBound20])⟩
def powerCertificate21 : PowerDigitsCertificate :=
  ⟨powerDigits21, powerDigits21_length, fun x hx =>
    (powerDigits21_lt x hx).trans_le (by norm_num [powerBound21])⟩
def powerCertificate22 : PowerDigitsCertificate :=
  ⟨powerDigits22, powerDigits22_length, fun x hx =>
    (powerDigits22_lt x hx).trans_le (by norm_num [powerBound22])⟩
def powerCertificate23 : PowerDigitsCertificate :=
  ⟨powerDigits23, powerDigits23_length, fun x hx =>
    (powerDigits23_lt x hx).trans_le (by norm_num [powerBound23])⟩
def powerCertificate24 : PowerDigitsCertificate :=
  ⟨powerDigits24, powerDigits24_length, fun x hx =>
    (powerDigits24_lt x hx).trans_le (by norm_num [powerBound24])⟩
def powerCertificate25 : PowerDigitsCertificate :=
  ⟨powerDigits25, powerDigits25_length, fun x hx =>
    (powerDigits25_lt x hx).trans_le (by norm_num [powerBound25])⟩
def powerCertificate26 : PowerDigitsCertificate :=
  ⟨powerDigits26, powerDigits26_length, fun x hx =>
    (powerDigits26_lt x hx).trans_le (by norm_num [powerBound26])⟩
def powerCertificate27 : PowerDigitsCertificate :=
  ⟨powerDigits27, powerDigits27_length, fun x hx =>
    (powerDigits27_lt x hx).trans_le (by norm_num [powerBound27])⟩
def powerCertificate28 : PowerDigitsCertificate :=
  ⟨powerDigits28, powerDigits28_length, fun x hx =>
    (powerDigits28_lt x hx).trans_le (by norm_num [powerBound28])⟩
def powerCertificate29 : PowerDigitsCertificate :=
  ⟨powerDigits29, powerDigits29_length, fun x hx =>
    (powerDigits29_lt x hx).trans_le (by norm_num [powerBound29])⟩
def powerCertificate30 : PowerDigitsCertificate :=
  ⟨powerDigits30, powerDigits30_length, fun x hx =>
    (powerDigits30_lt x hx).trans_le (by norm_num [powerBound30])⟩
def powerCertificate31 : PowerDigitsCertificate :=
  ⟨powerDigits31, powerDigits31_length, fun x hx =>
    (powerDigits31_lt x hx).trans_le (by norm_num [powerBound31])⟩
def powerCertificate32 : PowerDigitsCertificate :=
  ⟨powerDigits32, powerDigits32_length, fun x hx =>
    (powerDigits32_lt x hx).trans_le (by norm_num [powerBound32])⟩
def powerCertificate33 : PowerDigitsCertificate :=
  ⟨powerDigits33, powerDigits33_length, fun x hx =>
    (powerDigits33_lt x hx).trans_le (by norm_num [powerBound33])⟩
def powerCertificate34 : PowerDigitsCertificate :=
  ⟨powerDigits34, powerDigits34_length, fun x hx =>
    (powerDigits34_lt x hx).trans_le (by norm_num [powerBound34])⟩
def powerCertificate35 : PowerDigitsCertificate :=
  ⟨powerDigits35, powerDigits35_length, fun x hx =>
    (powerDigits35_lt x hx).trans_le (by norm_num [powerBound35])⟩
def powerCertificate36 : PowerDigitsCertificate :=
  ⟨powerDigits36, powerDigits36_length, fun x hx =>
    (powerDigits36_lt x hx).trans_le (by norm_num [powerBound36])⟩
def powerCertificate37 : PowerDigitsCertificate :=
  ⟨powerDigits37, powerDigits37_length, fun x hx =>
    (powerDigits37_lt x hx).trans_le (by norm_num [powerBound37])⟩
def powerCertificate38 : PowerDigitsCertificate :=
  ⟨powerDigits38, powerDigits38_length, fun x hx =>
    (powerDigits38_lt x hx).trans_le (by norm_num [powerBound38])⟩
def powerCertificate39 : PowerDigitsCertificate :=
  ⟨powerDigits39, powerDigits39_length, fun x hx =>
    (powerDigits39_lt x hx).trans_le (by norm_num [powerBound39])⟩
def powerCertificate40 : PowerDigitsCertificate :=
  ⟨powerDigits40, powerDigits40_length, fun x hx =>
    (powerDigits40_lt x hx).trans_le (by norm_num [powerBound40])⟩
def powerCertificate41 : PowerDigitsCertificate :=
  ⟨powerDigits41, powerDigits41_length, fun x hx =>
    (powerDigits41_lt x hx).trans_le (by norm_num [powerBound41])⟩
def powerCertificate42 : PowerDigitsCertificate :=
  ⟨powerDigits42, powerDigits42_length, fun x hx =>
    (powerDigits42_lt x hx).trans_le (by norm_num [powerBound42])⟩

def powerCertificateAt : Nat → PowerDigitsCertificate
  | 0 => powerCertificate0
  | 1 => powerCertificate1
  | 2 => powerCertificate2
  | 3 => powerCertificate3
  | 4 => powerCertificate4
  | 5 => powerCertificate5
  | 6 => powerCertificate6
  | 7 => powerCertificate7
  | 8 => powerCertificate8
  | 9 => powerCertificate9
  | 10 => powerCertificate10
  | 11 => powerCertificate11
  | 12 => powerCertificate12
  | 13 => powerCertificate13
  | 14 => powerCertificate14
  | 15 => powerCertificate15
  | 16 => powerCertificate16
  | 17 => powerCertificate17
  | 18 => powerCertificate18
  | 19 => powerCertificate19
  | 20 => powerCertificate20
  | 21 => powerCertificate21
  | 22 => powerCertificate22
  | 23 => powerCertificate23
  | 24 => powerCertificate24
  | 25 => powerCertificate25
  | 26 => powerCertificate26
  | 27 => powerCertificate27
  | 28 => powerCertificate28
  | 29 => powerCertificate29
  | 30 => powerCertificate30
  | 31 => powerCertificate31
  | 32 => powerCertificate32
  | 33 => powerCertificate33
  | 34 => powerCertificate34
  | 35 => powerCertificate35
  | 36 => powerCertificate36
  | 37 => powerCertificate37
  | 38 => powerCertificate38
  | 39 => powerCertificate39
  | 40 => powerCertificate40
  | 41 => powerCertificate41
  | 42 => powerCertificate42
  | _ => default

def powerDigitsAt (i : Nat) : List Nat :=
  (powerCertificateAt i).digits

lemma powerDigitsAt_length (i : Nat) :
    (powerDigitsAt i).length = 1765 :=
  (powerCertificateAt i).length_eq

lemma powerDigitsAt_lt (i x : Nat) (hx : x ∈ powerDigitsAt i) :
    x < 10 ^ 1467 :=
  (powerCertificateAt i).digits_lt x hx

def jRegularSeries (n : Nat) : TruncatedSeries :=
  tsOfNatDigits n powerDigits1

def digitScale (c : Nat) (xs : List Nat) : List Nat :=
  xs.map (c * ·)

def digitShift (s : Nat) (xs : List Nat) : List Nat :=
  List.replicate s 0 ++ xs

def digitExpand (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (List.replicate (p - 1) 0 ++ digitExpand p xs)

def phi41RowDigits (positive : Bool) (yDegree : Nat) : List Nat :=
  (Array.range 43).foldl (fun row xDegree =>
    digitAdd row (digitShift (42 - xDegree)
      (digitScale (phi41CoeffPart positive xDegree yDegree)
        (powerDigitsAt xDegree)))) []

def phi41PrincipalDigits (positive : Bool) : List Nat :=
  (Array.range 43).foldl (fun total yDegree =>
    digitAdd total (digitShift (1722 - 41 * yDegree)
      (digitMul (phi41RowDigits positive yDegree)
        (digitExpand 41 (powerDigitsAt yDegree))))) []

def phi41PrincipalSeries (n : Nat) : TruncatedSeries :=
  tsAdd n (tsOfNatDigits n (phi41PrincipalDigits true))
    (tsScale n (-1) (tsOfNatDigits n (phi41PrincipalDigits false)))

end Submission.Helpers
