import Submission.Obl.Quartic__quantum_list_verification.Tensor
import Submission.Obl.Quartic__randomized_totalization.FiniteLaw

set_option autoImplicit false

namespace Submission.Obl.Quartic__quantum_list_verification

open QueryComplexity
open Submission.Obl.Quartic__randomized_totalization

/-- The computational-basis measurement law of a normalized quantum algorithm. -/
noncomputable def measurement {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (x : Fin n → Bool) : Law (QBasis n w) where
  weight := fun s => Complex.normSq (A.finalState x s)
  nonneg := fun _ => Complex.normSq_nonneg _
  total := finalState_normSq A x

theorem measurement_accept {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (x : Fin n → Bool) :
    (measurement A x).expect (fun s => indicator (A.accept s = true)) =
      A.acceptProb x := by
  classical
  simp [Law.expect, measurement, indicator, QuantumAlgorithm.acceptProb, mul_ite]

theorem pi_expect_eval {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (μ : ι → Law α) (i : ι) (f : α → ℝ) :
    (Law.pi μ).expect (fun u => f (u i)) = (μ i).expect f := by
  rw [Law.expect_resample μ i]
  simp only [Function.update_self, Law.expect_const]

/-- The acceptance law of the OR of fresh verifier outcomes. -/
noncomputable def orProb {n v p r : ℕ} (B : Fin r → QuantumAlgorithm n v p)
    (x : Fin n → Bool) : ℝ :=
  (Law.pi (fun j => measurement (B j) x)).expect
    (fun u => indicator (∃ j, (B j).accept (u j) = true))

theorem orProb_nonneg {n v p r : ℕ} (B : Fin r → QuantumAlgorithm n v p)
    (x : Fin n → Bool) : 0 ≤ orProb B x :=
  Law.expect_nonneg _ (fun _ => indicator_nonneg _)

theorem orProb_le_sum {n v p r : ℕ} (B : Fin r → QuantumAlgorithm n v p)
    (x : Fin n → Bool) : orProb B x ≤ ∑ j, (B j).acceptProb x := by
  classical
  calc
    _ ≤ (Law.pi (fun j => measurement (B j) x)).expect
        (fun u => ∑ j, indicator ((B j).accept (u j) = true)) :=
      Law.expect_mono _ (fun _ => indicator_exists_le_sum _)
    _ = ∑ j, (Law.pi (fun j => measurement (B j) x)).expect
        (fun u => indicator ((B j).accept (u j) = true)) := Law.expect_sum _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (pi_expect_eval (fun k => measurement (B k) x) j
        (fun t => indicator ((B j).accept t = true))).trans (measurement_accept (B j) x)

theorem acceptProb_le_orProb {n v p r : ℕ} (B : Fin r → QuantumAlgorithm n v p)
    (x : Fin n → Bool) (j : Fin r) : (B j).acceptProb x ≤ orProb B x := by
  rw [← measurement_accept (B j) x, ← pi_expect_eval (fun j => measurement (B j) x) j]
  exact Law.expect_mono _ (fun u => indicator_mono (fun h => ⟨j, h⟩))

/-- The explicit compiler realizes the sequential list/OR measurement law. -/
theorem realize_or {n w q v p r : ℕ} (A : QuantumAlgorithm n w q)
    (V : QBasis n w → Fin r → QuantumAlgorithm n v p) :
    ∃ (W : ℕ) (B : QuantumAlgorithm n W (q + r * p)),
      ∀ x, B.acceptProb x = (measurement A x).expect (fun s => orProb (V s) x) := by
  classical
  obtain ⟨W, C, e, hc⟩ := tensor A r V
  let B : QuantumAlgorithm n W (q + r * p) :=
    ⟨C.U, C.init, fun z => decide (∃ j, (V (e z).1 j).accept ((e z).2 j) = true)⟩
  have hB (x : Fin n → Bool) : B.finalState x = C.finalState x := by
    simp only [QuantumAlgorithm.finalState, stateAfter_evolution]
    rfl
  refine ⟨W, B, ?_⟩
  intro x
  change (∑ z, if B.accept z then Complex.normSq (B.finalState x z) else 0) = _
  calc
    _ = ∑ z : QBasis n w × (Fin r → QBasis n v),
        Complex.normSq (A.finalState x z.1 * ∏ j, (V z.1 j).finalState x (z.2 j)) *
          indicator (∃ j, (V z.1 j).accept (z.2 j) = true) := by
      apply Fintype.sum_equiv e
      intro z
      have hz := hc x (e z).1 (e z).2
      rw [e.symm_apply_apply] at hz
      rw [hB, hz]
      simp [B, indicator, mul_ite]
    _ = _ := by
      simp only [orProb, Law.expect, measurement, Law.pi, Fintype.sum_prod_type,
        Complex.normSq_mul, map_prod, Finset.mul_sum, mul_assoc]

end Submission.Obl.Quartic__quantum_list_verification
