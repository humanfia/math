import Submission.Obl.Quartic__prepare_history.Preparation
import Submission.Obl.Quartic__execute_samplers.Assembly

set_option autoImplicit false

namespace Submission.Obl.Quartic__coherent_algorithm_mixture

open Matrix QueryComplexity
open Submission.Obl.Quartic__execute_samplers
open Submission.Obl.Quartic__prepare_history

/-- Prepare an arbitrary finite probability distribution and retain its label. -/
theorem prepare_distribution {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 1 ≤ n) (weight : ι → ℝ)
    (hw : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1) :
    ∃ (w : ℕ) (P : QuantumAlgorithm n w 0) (label : QBasis n w → ι),
      ∀ (x : Fin n → Bool) (f : ι → ℝ),
        massExpect P x (fun s => f (label s)) = ∑ j, weight j * f j := by
  classical
  have hi : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp at hsum
  let j₀ : ι := Classical.choice hi
  let i₀ : Fin n := ⟨0, by omega⟩
  let e := Fintype.equivFin ι
  let label : QBasis n (Fintype.card ι) → ι := fun s => e.symm s.2.2
  let v : QBasis n (Fintype.card ι) → ℂ := fun s =>
    if s.1 = i₀ ∧ s.2.1 = false then (Real.sqrt (weight (label s)) : ℂ) else 0
  have hv (s : QBasis n (Fintype.card ι)) :
      Complex.normSq (v s) =
        if s.1 = i₀ ∧ s.2.1 = false then weight (label s) else 0 := by
    dsimp [v]
    split_ifs
    · rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (hw _)]
    · exact Complex.normSq_zero
  have he (f : ι → ℝ) : (∑ z : Fin (Fintype.card ι), f (e.symm z)) = ∑ j, f j := by
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hvsum : ∑ s, Complex.normSq (v s) = 1 := by
    simp_rw [hv]
    simp only [QBasis, Fintype.sum_prod_type, label]
    simpa [he] using hsum
  let a : QBasis n (Fintype.card ι) := (i₀, false, e j₀)
  obtain ⟨U, hU⟩ := exists_preparation a v hvsum
  let P : QuantumAlgorithm n (Fintype.card ι) 0 := ⟨fun _ => U, a, fun _ => false⟩
  refine ⟨_, P, label, ?_⟩
  intro x f
  have hP : P.finalState x = v := hU
  simp only [massExpect, hP, hv, mul_ite, mul_zero]
  simp only [QBasis, Fintype.sum_prod_type, label]
  simpa [he, mul_comm] using
    (he (fun j => weight j * f j))

end Submission.Obl.Quartic__coherent_algorithm_mixture
