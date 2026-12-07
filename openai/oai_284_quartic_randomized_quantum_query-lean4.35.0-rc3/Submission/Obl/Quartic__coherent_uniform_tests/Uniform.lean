import Submission.Obl.Quartic__coherent_uniform_tests.Trees
import Submission.Obl.Quartic__coherent_uniform_tests.Model

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section
namespace Submission.Obl.Quartic__coherent_uniform_tests
open Matrix QueryComplexity

variable {n k d : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

def uniform (k : ℕ) : Fin k → ℝ := fun _ => (Real.sqrt (k : ℝ))⁻¹

theorem uniform_sq (j : Fin k) : (uniform k j) ^ 2 = (k : ℝ)⁻¹ := by
  rw [uniform, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

theorem uniform_mass (hk : 1 ≤ k) : mass (uniform k) = 1 := by
  simp only [mass, uniform_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (show k ≠ 0 by omega))

def indexedState (v : α → ℝ) (h : α → β) : α × β → ℝ :=
  fun s => if s.2 = h s.1 then v s.1 else 0

theorem acceptMass_indexed (v : α → ℝ) (h : α → β) (acc : α × β → Bool) :
    acceptMass (indexedState v h) acc = ∑ a, if acc (a, h a) then (v a) ^ 2 else 0 := by
  unfold acceptMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (h a)]
  · simp [indexedState]
  · intro b _ hb
    simp [indexedState, hb]
  · simp

theorem computePrefix_tensor (fallback : Fin n) (tests : α → DecisionTree n)
    (x : Fin n → Bool) (v : α → ℝ) (t : ℕ) (ht : t ≤ d) :
    ((computePrefix fallback tests (d := d) t).run x).val *ᵥ
      tensor v (Pi.single (fun _ => false) 1) =
        indexedState v (fun s => prefixHist fallback (tests s) x t) := by
  rw [tensor_expand, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, tensor_single, computePrefix_single _ _ _ _ t ht]
  ext ⟨a, h⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp [indexedState]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

def uniformTests (fallback : Fin n) (hk : 1 ≤ k) (tests : Fin k → DecisionTree n) :
    Program n (Fin k × (Fin d → Bool)) :=
  .seq ((Program.pure (prepare ⟨0, by omega⟩ (uniform k) (uniform_mass hk))).left)
    (computePrefix fallback tests d)

theorem uniformTests_cost (fallback : Fin n) (hk : 1 ≤ k) (tests : Fin k → DecisionTree n) :
    (uniformTests fallback hk tests (d := d)).cost = 2 * d := by
  simp [uniformTests, Program.cost, Program.cost_left, computePrefix_cost _ _ d le_rfl]

theorem uniformTests_state (fallback : Fin n) (hk : 1 ≤ k) (tests : Fin k → DecisionTree n)
    (x : Fin n → Bool) :
    ((uniformTests fallback hk tests (d := d)).run x).val *ᵥ
      Pi.single ((⟨0, by omega⟩ : Fin k), fun _ => false) 1 =
        indexedState (uniform k) (fun s => prefixHist fallback (tests s) x d) := by
  rw [← tensor_single]
  simp only [uniformTests, Program.run, gate_mul_apply]
  rw [Program.run_left_tensor]
  simp only [Program.run, prepare_apply]
  exact computePrefix_tensor fallback tests x (uniform k) d le_rfl

/-- Exact coherent evaluation of a uniformly selected depth-d decision tree. -/
theorem coherent_uniform_tests : ∀ (n k d : ℕ) (tests : Fin k → DecisionTree n),
    1 ≤ n → 1 ≤ k → (∀ j, (tests j).depth ≤ d) →
    ∃ (w : ℕ) (A : QuantumAlgorithm n w (2 * d)),
      ∀ x, A.acceptProb x =
        (∑ j, if (tests j).eval x = false then (1 : ℝ) else 0) / (k : ℝ) := by
  intro n k d tests hn hk hdepth
  let fallback : Fin n := ⟨0, by omega⟩
  let P := uniformTests fallback hk tests (d := d)
  let acc : Fin k × (Fin d → Bool) → Bool :=
    fun s => !(treeOutput (treePath (tests s.1) (histRead s.2) d))
  obtain ⟨w, q, A, hq, hlaw⟩ := P.exists_algorithm fallback
    ((⟨0, by omega⟩ : Fin k), fun _ => false) acc
  have hcost : q = 2 * d := hq.trans (uniformTests_cost fallback hk tests)
  clear hq
  subst q
  refine ⟨w, A, ?_⟩
  intro x
  rw [hlaw, uniformTests_state, acceptMass_indexed]
  simp only [acc, compute_output fallback tests hdepth x, Bool.not_eq_true,
    uniform_sq]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  cases hb : (tests j).eval x <;> simp [hb]

end Submission.Obl.Quartic__coherent_uniform_tests
