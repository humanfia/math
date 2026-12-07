import Submission.Obl.Root.GaussianWeakAdjoint

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Lib.EntropyRemainder

variable {m : ℕ}
local notation "γ" => stdGaussian (E m)

/-- Matrix weak divergence may be tested against any bounded matrix H1 field. -/
theorem weak_trace_testing {H k : E m → Mat m} {v K : Fin m → E m → Mat m}
    (hH : SquareIntegrable H) (hv : ∀ r, SquareIntegrable (v r))
    (hk : ∀ i j, MemLp (fun x => k x i j) ⊤ γ) (hK : ∀ r, SquareIntegrable (K r))
    (hdiv : WeakDivergence H v)
    (hwk : ∀ i j, HasWeakGradient (fun x => k x i j) (fun r x => K r x i j)) :
    expectation (fun x => Matrix.trace (H x * k x)) =
      ∑ r, expectation (fun x => Matrix.trace (v r x * K r x)) := by
  have hkL (i j) : MemLp (fun x => k x i j) 2 γ := (hk i j).mono_exponent le_top
  rw [expectation_trace_mul hH hkL]
  simp_rw [expectation_trace_mul (hv _) (hK _)]
  calc
    _ = ∑ i, ∑ j, ∑ r, expectation (fun x => v r x i j * K r x j i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact weak_h1_testing_bounded (hH i j) (fun r => hv r i j) (hk j i)
        (fun r => hK r j i) (hdiv i j) (hwk j i)
    _ = ∑ i, ∑ r, ∑ j, expectation (fun x => v r x i j * K r x j i) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Constant weights in the matrix trace need no commutation hypothesis. -/
theorem weighted_trace_testing {H k : E m → Mat m} {v K : Fin m → E m → Mat m}
    (hH : SquareIntegrable H) (hv : ∀ r, SquareIntegrable (v r))
    (hk : ∀ i j, MemLp (fun x => k x i j) ⊤ γ) (hK : ∀ r, SquareIntegrable (K r))
    (hdiv : WeakDivergence H v)
    (hwk : ∀ i j, HasWeakGradient (fun x => k x i j) (fun r x => K r x i j))
    (T : Mat m) :
    expectation (fun x => Matrix.trace (T * H x * k x)) =
      ∑ r, expectation (fun x => Matrix.trace (T * v r x * K r x)) :=
  weak_trace_testing (squareIntegrable_const_mul T hH)
    (fun r => squareIntegrable_const_mul T (hv r)) hk hK (hdiv.const_mul hH hv T) hwk

end Submission.Obl.Root.GaussianH1Duality
