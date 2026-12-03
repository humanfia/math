import Submission.Obl.Quartic__forrelation_easy.QuantumWalsh
import Submission.Obl.Quartic__forrelation_easy.CircuitWalshAlgebra

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Quartic__forrelation_easy

open scoped BigOperators Matrix

noncomputable section

namespace PhaseProgram

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Apply the vertex signs from the right endpoint to the left endpoint, with
one kernel gate between consecutive signs. -/
def chain (U : Matrix.unitaryGroup I ℂ) :
    (r : ℕ) → (Fin (r + 1) → I → Fin n) → PhaseProgram n I
  | 0, addr => .query (fun _ => true) (addr 0) .nil
  | r + 1, addr => (chain U r (fun h => addr h.succ)).append
      (.gate U (.query (fun _ => true) (addr 0) .nil))

@[simp] theorem cost_chain (U : Matrix.unitaryGroup I ℂ) (r : ℕ)
    (addr : Fin (r + 1) → I → Fin n) : (chain U r addr).cost = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [chain, cost, ih]

/-- The coherent chain has the weighted-path semantics from the arithmetic proof. -/
theorem run_chain (U : Matrix.unitaryGroup I ℂ) (r : ℕ)
    (addr : Fin (r + 1) → I → Fin n) (x : Fin n → Bool) (c : ℂ) (i : I) :
    (chain U r addr).run x (fun _ => c) i =
      c * WeightedChain.vector (U : Matrix I I ℂ) r
        (fun h j => bitSign (x (addr h j))) i := by
  induction r generalizing i with
  | zero => simp [chain, run, WeightedChain.vector, mul_comm]
  | succ r ih =>
    simp only [chain, run_append, run, Bool.true_and]
    simp only [Matrix.mulVec, dotProduct, ih, WeightedChain.vector]
    simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

end PhaseProgram

/-- The raw Walsh kernel, without its normalizing power of two. -/
def walshKernel (t : ℕ) (p q : Fin (4 ^ t)) : ℂ :=
  ∏ b : Fin (2 * t), bitSign (p.val.testBit b.val && q.val.testBit b.val)

private theorem walsh_as_scaled_kernel (t : ℕ) :
    (walsh t : Matrix (Fin (4 ^ t)) (Fin (4 ^ t)) ℂ) =
      fun p q => (2 : ℂ)⁻¹ ^ t * walshKernel t p q := by
  ext p q
  simp [walsh_apply, walshKernel, div_eq_mul_inv, mul_comm]

/-- The finite coherent circuit that prepares and measures the uniform vector. -/
def projectionProgram (k t : ℕ) : PhaseProgram ((k + 2) * (4 ^ t)) (Fin (4 ^ t)) :=
  .gate (walsh t)
    ((PhaseProgram.chain (walsh t) (k + 1)
      (fun h p => finProdFinEquiv (h, p))).append (.gate (walsh t) .nil))

@[simp] theorem cost_projectionProgram (k t : ℕ) :
    (projectionProgram k t).cost = k + 2 := by
  simp [projectionProgram, PhaseProgram.cost]

/-- The amplitude of the zero outcome is the explicit normalized path sum. -/
theorem projection_amplitude (k t : ℕ)
    (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
    (projectionProgram k t).run a (Pi.single ⟨0, by positivity⟩ 1) ⟨0, by positivity⟩ =
      (2 : ℂ)⁻¹ ^ (t * (k + 3)) *
        ∑ p : Fin (k + 2) → Fin (4 ^ t),
          (∏ h : Fin (k + 2), bitSign (a (finProdFinEquiv (h, p h)))) *
            (∏ h : Fin (k + 1), walshKernel t (p h.castSucc) (p h.succ)) := by
  simp only [projectionProgram, PhaseProgram.run, PhaseProgram.run_append,
    walsh_prepare]
  simp only [Matrix.mulVec, dotProduct, PhaseProgram.run_chain]
  have hw (p : Fin (4 ^ t)) : walsh t ⟨0, by positivity⟩ p = (2 : ℂ)⁻¹ ^ t := by
    simp [walsh_apply]
  simp only [hw]
  simp only [← mul_assoc, ← Finset.mul_sum]
  rw [walsh_as_scaled_kernel, WeightedChain.normalized_path_sum]
  simp only [WeightedChain.weight]
  rw [← mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  ring

/-- The real path polynomial from the frozen theorem. -/
def forrelationValue (k t : ℕ) (a : Fin ((k + 2) * (4 ^ t)) → Bool) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t),
    (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) *
    (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
      if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

/-- Exact normalization, including the case `t = 0`. -/
theorem projection_amplitude_eq (k t : ℕ)
    (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
    (projectionProgram k t).run a (Pi.single ⟨0, by positivity⟩ 1) ⟨0, by positivity⟩ =
      (forrelationValue k t a : ℂ) := by
  rw [projection_amplitude]
  have hden : (4 : ℂ) ^ t * (2 : ℂ) ^ (t * (k + 1)) = (2 : ℂ) ^ (t * (k + 3)) := by
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    ring
  simp only [forrelationValue]
  push_cast
  simp only [walshKernel, bitSign, apply_ite, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hden]
  rw [inv_pow, div_eq_mul_inv]
  exact mul_comm (G := ℂ) _ _

/-- The projection algorithm, in the exact standard bit-oracle model. -/
theorem forrelation_projection (k t : ℕ) :
    ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm ((k + 2) * (4 ^ t)) w q),
      q ≤ 2 * (k + 2) ∧ ∀ a : Fin ((k + 2) * (4 ^ t)) → Bool,
        A.acceptProb a = (forrelationValue k t a) ^ 2 := by
  let z : Fin (4 ^ t) := ⟨0, by positivity⟩
  obtain ⟨w, q, A, hq, hA⟩ := (projectionProgram k t).exists_algorithm
    ⟨0, by positivity⟩ z (fun i => decide (i = z))
  refine ⟨w, q, A, ?_, ?_⟩
  · simpa using hq.le
  · intro a
    rw [hA]
    simp only [decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show z = ⟨0, by positivity⟩ by rfl, projection_amplitude_eq]
    simp [pow_two]

end

end Submission.Obl.Quartic__forrelation_easy
