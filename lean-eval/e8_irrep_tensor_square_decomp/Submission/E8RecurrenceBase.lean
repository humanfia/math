import Submission.E8WeylReduce

namespace Submission.E8RecurrenceCertificate

open Submission.E8WeightLabels Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure CoeffRow where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  c9 : ℤ
deriving DecidableEq

@[ext]
theorem CoeffRow.ext' {x y : CoeffRow}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3)
    (h4 : x.c4 = y.c4) (h5 : x.c5 = y.c5)
    (h6 : x.c6 = y.c6) (h7 : x.c7 = y.c7)
    (h8 : x.c8 = y.c8) (h9 : x.c9 = y.c9) : x = y := by
  cases x
  cases y
  simp_all

instance coeffRowAddZero : AddZeroClass CoeffRow where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2,
    x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6,
    x.c7 + y.c7, x.c8 + y.c8, x.c9 + y.c9⟩
  zero_add x := by
    apply CoeffRow.ext'
    all_goals change 0 + _ = _
    all_goals omega
  add_zero x := by
    apply CoeffRow.ext'
    all_goals change _ + 0 = _
    all_goals omega

instance : AddCommMonoid CoeffRow where
  nsmul n x := nsmulRec n x
  add_assoc x y z := by
    apply CoeffRow.ext'
    all_goals change _ + _ + _ = _ + (_ + _)
    all_goals omega
  add_comm x y := by
    apply CoeffRow.ext'
    all_goals change _ + _ = _ + _
    all_goals omega
  __ := coeffRowAddZero

def CoeffRow.get (row : CoeffRow) : Fin 10 → ℤ :=
  ![row.c0, row.c1, row.c2, row.c3, row.c4,
    row.c5, row.c6, row.c7, row.c8, row.c9]

def CoeffRow.ofFun (f : Fin 10 → ℤ) : CoeffRow :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9⟩

def CoeffRow.single (n : Fin 10) (v : ℤ) : CoeffRow :=
  CoeffRow.ofFun fun j ↦ if n = j then v else 0

def shiftedRootValue (d : Fin 10) (a : E8RootSystem.Index)
    (k : ℕ) : ℤ :=
  ∑ i : Fin 8, E8RootSystem.simpleCoeff a i *
    shiftLabel (ambientLabel d) a (k + 1) i

def rhsTerm (d : Fin 10) (a : E8RootSystem.Index)
    (k : ℕ) : CoeffRow :=
  match ambientIndex
      (reducePacked 100 (shiftLabel (ambientLabel d) a (k + 1))) with
  | none => 0
  | some n => CoeffRow.single n (2 * shiftedRootValue d a k)

def rhsRow (d : Fin 10) : CoeffRow :=
  ∑ a ∈ HighestWeightData.positiveRoots,
    ∑ k ∈ Finset.range 8, rhsTerm d a k

def expectedCoefficient : Fin 10 → Fin 10 → ℤ :=
  ![![0, 480, 960, 1440, 0, 0, 0, 0, 0, 0],
    ![0, 0, 8, 12, 336, 560, 0, 0, 252, 504],
    ![0, 0, 0, 12, 0, 448, 0, 0, 0, 252],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 0, 0, 28, 216, 144, 0, 324],
    ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 12, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 336, 0, 0, 112],
    ![0, 0, 0, 0, 168, 0, 336, 384, 0, 112],
    ![0, 0, 0, 0, 0, 72, 120, 0, 0, 0]]

def expectedRow (d : Fin 10) : CoeffRow :=
  CoeffRow.ofFun (expectedCoefficient d)

abbrev RowStatement (d : Fin 10) : Prop := rhsRow d = expectedRow d

end Submission.E8RecurrenceCertificate
