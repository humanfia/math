/-
Adapted from: here:o062
Original proof: o062/x0212, 71f65b82, Submission/Obl/k4_scalar_mesh_projection/NormalizedPolynomialWitnesses.lean.
Original law, observed physical palettes and witness rows remain unnormalized.
-/

import Submission.Lib.K4ScalarCoreAssembly.OriginalBlockRemez
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory

/-- Normalize an actual original qualifying row and its polynomials
together. The original common row gives one common normalized row. -/
theorem exists_normalized_block_polynomial_witnesses {ι : Type*}
    (P : ι → Polynomial ℝ) (D : ℕ) (hP : ∀ i, (P i).natDegree ≤ D)
    (t0 h η E : ℝ) (hh : 0 < h) (hη : 0 ≤ η)
    (G : ι → ℝ → ℝ) (S : Set ℝ) (hSm : MeasurableSet S)
    (hS : S ⊆ Icc t0 (t0+h)) (hmass : ENNReal.ofReal (h*η) ≤ volume S)
    (hfit : ∀ t ∈ S, ∀ i, |G i t-(P i).eval t| ≤ E) :
    ∃ (Q : ι → Polynomial ℝ) (U : Set ℝ),
      (∀ i, (Q i).natDegree ≤ D) ∧ MeasurableSet U ∧ U ⊆ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal η ≤ volume U ∧
      (∀ t i, (Q i).eval t=(P i).eval (t0+h*t)) ∧
      ∀ t ∈ U, ∀ i, |G i (t0+h*t)-(Q i).eval t| ≤ E := by
  let A : Polynomial ℝ := Polynomial.C t0+Polynomial.C h*Polynomial.X
  let Q (i : ι) := (P i).comp A
  let U := (fun t : ℝ => t0+h*t) ⁻¹' S
  have hA : A.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hdegree (i : ι) : (Q i).natDegree ≤ D :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (hP i) hA).trans_eq (Nat.mul_one D))
  have hUm : MeasurableSet U :=
    hSm.preimage (measurable_const.add (measurable_const.mul measurable_id))
  have hU : U ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨hl,hu⟩ := hS ht
    change t0 ≤ t0+h*t at hl
    change t0+h*t ≤ t0+h at hu
    constructor <;> nlinarith
  have heval (t : ℝ) (i : ι) : (Q i).eval t=(P i).eval (t0+h*t) := by
    simp only [Q,A,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X]
  refine ⟨Q,U,hdegree,hUm,hU,
    normalized_original_row_measure t0 h η hh hη S hSm hmass,heval,?_⟩
  intro t ht i
  rw [heval]
  exact hfit (t0+h*t) ht i

end Submission.Lib.K4ScalarCoreAssembly
