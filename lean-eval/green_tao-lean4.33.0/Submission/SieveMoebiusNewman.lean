import Submission.SieveMoebiusContinuation

namespace Submission.SieveMoebiusNewman

open Complex Filter Finset Set Topology
open Submission.SieveMoebiusLSeries
open Submission.SieveMoebiusContinuation

noncomputable def newmanCoprimeMoebius
    (modulus : ℕ) [NeZero modulus] (z : ℂ) : ℂ :=
  regularizedCoprimeMoebius modulus (1 + z)

lemma newmanCoprimeMoebius_eq_lSeries_div
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    newmanCoprimeMoebius modulus z =
      coprimeMoebiusLSeries modulus (1 + z) / z := by
  simpa [newmanCoprimeMoebius] using
    regularizedCoprimeMoebius_eq_lSeries_div modulus
      (s := 1 + z) (by simpa using hz)

theorem continuousOn_newmanCoprimeMoebius
    (modulus : ℕ) [NeZero modulus] :
    ContinuousOn (newmanCoprimeMoebius modulus)
      {z : ℂ | 0 ≤ z.re} := by
  apply (continuousOn_regularizedCoprimeMoebius modulus).comp
    (continuous_const.add continuous_id).continuousOn
  intro z hz
  simpa using hz

theorem differentiableOn_newmanCoprimeMoebius
    (modulus : ℕ) [NeZero modulus] :
    DifferentiableOn ℂ (newmanCoprimeMoebius modulus)
      {z : ℂ | 0 ≤ z.re} := by
  have hShift : Differentiable ℂ (fun z : ℂ => 1 + z) :=
    differentiable_const (c := (1 : ℂ)) |>.add differentiable_id
  apply (differentiableOn_regularizedCoprimeMoebius modulus).comp
    hShift.differentiableOn
  intro z hz
  simpa using hz

lemma newmanCoprimeMoebius_ne_zero
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 ≤ z.re) :
    newmanCoprimeMoebius modulus z ≠ 0 := by
  rw [newmanCoprimeMoebius, regularizedCoprimeMoebius]
  exact inv_ne_zero
    (LFunctionTrivChar₁_ne_zero_of_one_le_re modulus (by simpa using hz))

theorem newmanCoprimeMoebius_zero
    (modulus : ℕ) [NeZero modulus] :
    newmanCoprimeMoebius modulus 0 =
      (modulus : ℂ) / Nat.totient modulus := by
  simpa [newmanCoprimeMoebius] using regularizedCoprimeMoebius_one modulus

noncomputable def coprimeMoebiusBoundaryRemainder
    (modulus : ℕ) [NeZero modulus] (z : ℂ) : ℂ :=
  newmanCoprimeMoebius modulus z -
    (modulus : ℂ) / Nat.totient modulus

theorem continuousOn_coprimeMoebiusBoundaryRemainder
    (modulus : ℕ) [NeZero modulus] :
    ContinuousOn (coprimeMoebiusBoundaryRemainder modulus)
      {z : ℂ | 0 ≤ z.re} :=
  (continuousOn_newmanCoprimeMoebius modulus).sub continuousOn_const

lemma coprimeMoebiusBoundaryRemainder_zero
    (modulus : ℕ) [NeZero modulus] :
    coprimeMoebiusBoundaryRemainder modulus 0 = 0 := by
  rw [coprimeMoebiusBoundaryRemainder, newmanCoprimeMoebius_zero, sub_self]

lemma norm_coprimeMoebiusCoefficient_le_one
    (modulus value : ℕ) :
    ‖coprimeMoebiusCoefficient modulus value‖ ≤ 1 := by
  rw [coprimeMoebiusCoefficient_eq_ite]
  split_ifs
  · norm_cast
    exact ArithmeticFunction.abs_moebius_le_one (n := value)
  · simp

theorem sum_norm_coprimeMoebiusCoefficient_le
    (modulus bound : ℕ) :
    (∑ value ∈ Icc 1 bound,
      ‖coprimeMoebiusCoefficient modulus value‖) ≤ bound := by
  calc
    (∑ value ∈ Icc 1 bound,
        ‖coprimeMoebiusCoefficient modulus value‖) ≤
        ∑ _value ∈ Icc 1 bound, (1 : ℝ) := by
      exact sum_le_sum fun value _ => norm_coprimeMoebiusCoefficient_le_one modulus value
    _ ≤ bound := by simp

lemma newmanCoprimeMoebius_modulus_one_zero :
    newmanCoprimeMoebius 1 0 = 1 := by
  simpa using newmanCoprimeMoebius_zero 1

lemma coprimeMoebiusBoundaryRemainder_modulus_one_zero :
    coprimeMoebiusBoundaryRemainder 1 0 = 0 := by
  exact coprimeMoebiusBoundaryRemainder_zero 1

end Submission.SieveMoebiusNewman
