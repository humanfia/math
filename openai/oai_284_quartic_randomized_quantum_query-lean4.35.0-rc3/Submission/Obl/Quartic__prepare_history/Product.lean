import Submission.Obl.Quartic__quantum_list_verification.Tensor

set_option autoImplicit false

namespace Submission.Obl.Quartic__prepare_history

open Matrix QueryComplexity
open Submission.Obl.Quartic__quantum_list_verification

/-- Summing independent successful outcomes gives the product of their success masses. -/
theorem sum_all_success {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → α → Prop) [∀ j, DecidablePred (P j)] (f : ι → α → ℝ) :
    (∑ u : ι → α, if ∀ j, P j (u j) then ∏ j, f j (u j) else 0) =
      ∏ j, ∑ a, if P j a then f j a else 0 := by
  classical
  simp_rw [← Fintype.prod_ite_zero]
  exact (Fintype.prod_sum (fun j a => if P j a then f j a else 0)).symm

/-- Compute a coarse event by summing its retained-outcome fibers. -/
theorem sum_by_outcome {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → ℝ) (out : α → β) (P : β → Prop) [DecidablePred P] :
    (∑ a, if P (out a) then f a else 0) =
      ∑ b, if P b then ∑ a, if out a = b then f a else 0 else 0 := by
  classical
  symm
  calc
    _ = ∑ b, ∑ a, if out a = b then (if P b then f a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : P b <;> simp [hb]
    _ = _ := by
      rw [Finset.sum_comm]
      simp

/-- Retain the first measurement outcome and accept precisely when all fresh runs accept. -/
theorem tensor_all {n w q v p : ℕ} (A : QuantumAlgorithm n w q) (r : ℕ)
    (B : QBasis n w → Fin r → QuantumAlgorithm n v p) :
    ∃ (W : ℕ) (C : QuantumAlgorithm n W (q + r * p))
      (out : QBasis n W → QBasis n w),
      ∀ (x : Fin n → Bool) (s : QBasis n w),
        (∑ z, if C.accept z = true ∧ out z = s then
          Complex.normSq (C.finalState x z) else 0) =
        Complex.normSq (A.finalState x s) * ∏ j, (B s j).acceptProb x := by
  classical
  obtain ⟨W, D, e, hD⟩ := tensor A r B
  let C : QuantumAlgorithm n W (q + r * p) :=
    ⟨D.U, D.init, fun z => decide (∀ j, (B (e z).1 j).accept ((e z).2 j) = true)⟩
  have hC (x : Fin n → Bool) : C.finalState x = D.finalState x := by
    simp only [QuantumAlgorithm.finalState, stateAfter_evolution]
    rfl
  refine ⟨W, C, fun z => (e z).1, ?_⟩
  intro x s
  calc
    _ = ∑ z : QBasis n w × (Fin r → QBasis n v),
        if (∀ j, (B z.1 j).accept (z.2 j) = true) ∧ z.1 = s then
          Complex.normSq (A.finalState x z.1) *
            ∏ j, Complex.normSq ((B z.1 j).finalState x (z.2 j)) else 0 := by
      apply Fintype.sum_equiv e
      intro z
      have hz := hD x (e z).1 (e z).2
      rw [e.symm_apply_apply] at hz
      rw [hC, hz, Complex.normSq_mul, map_prod]
      simp [C]
    _ = Complex.normSq (A.finalState x s) *
        ∑ u : Fin r → QBasis n v, if ∀ j, (B s j).accept (u j) = true then
          ∏ j, Complex.normSq ((B s j).finalState x (u j)) else 0 := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ t : QBasis n w, if t = s then
            Complex.normSq (A.finalState x t) *
              ∑ u : Fin r → QBasis n v, if ∀ j, (B t j).accept (u j) = true then
                ∏ j, Complex.normSq ((B t j).finalState x (u j)) else 0
            else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : t = s <;> simp [ht, Finset.mul_sum, mul_ite]
        _ = _ := by simp
    _ = _ := by
      apply congrArg (fun z : ℝ => Complex.normSq (A.finalState x s) * z)
      convert (sum_all_success (fun j t => (B s j).accept t = true)
        (fun j t => Complex.normSq ((B s j).finalState x t))) using 1
      · apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> rfl
      · simp [QuantumAlgorithm.acceptProb]

end Submission.Obl.Quartic__prepare_history
