/-
Adapted from: here:o062
Original source: o062/x0212, d293fdb3, Submission/Obl/k4_scalar_mesh_projection/LongWitnessCoefficients.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreTools.Simulation.CoefficientBounds
import Submission.Lib.K4PolynomialRemez
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory

/-- Each polynomial's own original long witness row controls its
coefficients. Different polynomials need not share witness times. -/
theorem exists_long_witness_coefficient_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      ∀ (S : Set ℝ) (g : ℝ → ℝ) (η H ρ : ℝ),
      0 < η → η ≤ 1 → 0 ≤ H → 0 ≤ ρ → S ⊆ Icc (0 : ℝ) 1 →
      ENNReal.ofReal η ≤ volume S →
      (∀ t ∈ S, |g t| ≤ H) → (∀ t ∈ S, |g t-p.eval t| ≤ ρ) →
      ∀ k : ℕ, |p.coeff k| ≤ C*(8*((D : ℝ)+1)/η)^D*(H+ρ) := by
  obtain ⟨C,hC,hcoeff⟩ := Submission.Lib.K4ScalarCoreTools.Simulation.Switching.exists_univariate_coefficient_constant D
  refine ⟨C,hC,?_⟩
  intro p hp S g η H ρ hη hη1 hH hρ hS hmass hG hfit
  have hbound (t : ℝ) (ht : t ∈ S) : |p.eval t| ≤ H+ρ := by
    have htri := abs_add_le (p.eval t-g t) (g t)
    rw [sub_add_cancel] at htri
    have hfit' : |p.eval t-g t| ≤ ρ := by simpa only [abs_sub_comm] using hfit t ht
    linarith [hG t ht]
  have hnorm := Submission.Lib.K4PolynomialRemez.polynomial_remez_unit p D hp S
    hη hη1 (add_nonneg hH hρ) hS hmass hbound
  intro k
  have hfactor : 0 ≤ (8*((D : ℝ)+1)/η)^D*(H+ρ) := by positivity
  exact (hcoeff p hp _ hfactor hnorm k).trans_eq (by ring)

end Submission.Lib.K4ScalarCoreAssembly
