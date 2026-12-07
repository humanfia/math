import Submission.Lib.LevelThirteenChartPairs
namespace Submission.Obl.Mazur__x13_reduced_chart_pair_mod_two.Seed
open Polynomial Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
noncomputable section
variable {R : Type*} [CommRing R]
def backG (R : Type*) [CommRing R] : R[X] := X^4*(X+1)
def backH (R : Type*) [CommRing R] : R[X] := 1+X+X^3
abbrev Back (R : Type*) [CommRing R] := QuadraticAlgebra R[X] (backG R) (-backH R)
private def flip {a b : R[X]} (a' b' : R[X]) (n : ℕ) (z : QuadraticAlgebra R[X] a b) :
    QuadraticAlgebra R[X] a' b' := ⟨reflect (n+3) z.re, reflect n z.im⟩
def toBack (n : ℕ) (z : Chart R) : Back R := flip _ _ n z
def toFront (n : ℕ) (z : Back R) : Chart R := flip _ _ n z
@[simp] theorem front_back (n : ℕ) (z : Chart R) : toFront n (toBack n z) = z := by
  apply QuadraticAlgebra.ext <;> simp [toFront,toBack,flip]
@[simp] theorem back_front (n : ℕ) (z : Back R) : toBack n (toFront n z) = z := by
  apply QuadraticAlgebra.ext <;> simp [toFront,toBack,flip]
end
end Submission.Obl.Mazur__x13_reduced_chart_pair_mod_two.Seed
