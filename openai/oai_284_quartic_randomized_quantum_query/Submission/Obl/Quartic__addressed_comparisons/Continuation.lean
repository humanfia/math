import Submission.Obl.Quartic__addressed_comparisons.Statements
import Submission.Obl.Quartic__addressed_comparisons.Measurement
import Submission.Obl.Quartic__coherent_uniform_tests.Uniform
import Submission.Obl.Quartic__execute_samplers.Bind

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_comparisons

open QueryComplexity
open Submission.Obl.Quartic__execute_samplers
open Submission.Obl.Quartic__quantum_list_verification

/-- Choose a new final computational-basis measurement. -/
def measured {n w q : ℕ} (A : QuantumAlgorithm n w q) (accept : QBasis n w → Bool) :
    QuantumAlgorithm n w q := ⟨A.U, A.init, accept⟩

@[simp] theorem measured_accept {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (accept : QBasis n w → Bool) (z : QBasis n w) :
    (measured A accept).accept z = accept z := rfl

@[simp] theorem measured_final {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (accept : QBasis n w → Bool) (x : Fin n → Bool) :
    (measured A accept).finalState x = A.finalState x := by
  simp only [QuantumAlgorithm.finalState, stateAfter_evolution]
  rfl

/-- Read the child's accepting bit in the accepted deferred-measurement bind. -/
theorem bind_acceptance {n w q r : ℕ} (A : QuantumAlgorithm n w q)
    (v : QBasis n w → ℕ) (B : ∀ s, QuantumAlgorithm n (v s) r) :
    ∃ (W : ℕ) (C : QuantumAlgorithm n W (q + r)),
      ∀ x, C.acceptProb x = massExpect A x (fun s => (B s).acceptProb x) := by
  classical
  obtain ⟨W, D, decode, hD⟩ := dependent_bind A v B
  let C := measured D (fun z => (B (decode z).1).accept (decode z).2)
  refine ⟨W, C, ?_⟩
  intro x
  calc
    C.acceptProb x = massExpect D x (fun z =>
        if (B (decode z).1).accept (decode z).2 then 1 else 0) := by
      simp [C, QuantumAlgorithm.acceptProb, massExpect, ite_mul]
    _ = massExpect A x (fun s => massExpect (B s) x
        (fun u => if (B s).accept u then 1 else 0)) :=
      hD x (fun su => if (B su.1).accept su.2 then 1 else 0)
    _ = _ := by
      congr 1
      funext s
      simp [massExpect, QuantumAlgorithm.acceptProb, ite_mul]

/-- A direct sum makes a finite family of accepting algorithms share a workspace. -/
theorem common_acceptance {n q : ℕ} (J : Type) [Fintype J]
    (v : J → ℕ) (A : ∀ j, QuantumAlgorithm n (v j) q) :
    ∃ (W : ℕ) (B : J → QuantumAlgorithm n W q),
      ∀ j x, (B j).acceptProb x = (A j).acceptProb x := by
  classical
  let W := Fintype.card (Σ j, Fin (v j))
  let B := fun j => measured (familyAlgorithm v A j) (fun z =>
    (A (familyBasisEquiv n v z).1).accept (familyBasisEquiv n v z).2)
  refine ⟨W, B, ?_⟩
  intro j x
  calc
    (B j).acceptProb x = massExpect (familyAlgorithm v A j) x (fun z =>
        if (A (familyBasisEquiv n v z).1).accept (familyBasisEquiv n v z).2
          then 1 else 0) := by
      simp [B, QuantumAlgorithm.acceptProb, massExpect, ite_mul]
    _ = massExpect (A j) x (fun s => if (A j).accept s then 1 else 0) :=
      familyAlgorithm_expect v A j x (fun su => if (A su.1).accept su.2 then 1 else 0)
    _ = _ := by simp [massExpect, QuantumAlgorithm.acceptProb, ite_mul]

/-- An unused fresh query preserves the measured acceptance probability. -/
theorem one_more_query {n w q : ℕ} (A : QuantumAlgorithm n w q) :
    ∃ (W : ℕ) (B : QuantumAlgorithm n W (q + 1)),
      ∀ x, B.acceptProb x = A.acceptProb x := by
  let D := fun s : QBasis n w =>
    (⟨fun _ => 1, (A.init.1, false, 0), fun _ => A.accept s⟩ : QuantumAlgorithm n 1 1)
  obtain ⟨W, B, hB⟩ := bind_acceptance A (fun _ => 1) D
  refine ⟨W, B, ?_⟩
  intro x
  rw [hB]
  have hD : ∀ s, (D s).acceptProb x = if A.accept s then 1 else 0 := by
    intro s
    have hn := finalState_normSq (D s) x
    by_cases hs : A.accept s
    · simpa [QuantumAlgorithm.acceptProb, D, hs] using hn
    · simp [QuantumAlgorithm.acceptProb, D, hs]
  simp only [hD]
  simp [massExpect, QuantumAlgorithm.acceptProb, ite_mul]

/-- One deterministic tree can be measured exactly in the accepted uniform-test compiler. -/
theorem tree_algorithm {n d : ℕ} (T : DecisionTree n) (hn : 1 ≤ n) (hd : T.depth ≤ d) :
    ∃ (w : ℕ) (A : QuantumAlgorithm n w (2 * d)),
      ∀ x, A.acceptProb x = if T.eval x then 1 else 0 := by
  classical
  obtain ⟨w, A, hA⟩ :=
    Submission.Obl.Quartic__coherent_uniform_tests.coherent_uniform_tests
      n 1 d (fun _ => T) hn (by omega) (fun _ => hd)
  let B := measured A (fun s => !(A.accept s))
  refine ⟨w, B, ?_⟩
  intro x
  have hb : B.acceptProb x = 1 - A.acceptProb x := by
    simpa [B, QuantumAlgorithm.acceptProb] using
      boolean_outcome_mass (A.finalState x) A.accept (finalState_normSq A x) false
  rw [hb, hA]
  cases T.eval x <;> simp

/-- The remaining continuation interface follows from accepted tree evaluation and bind. -/
theorem tree_continuation_from_library : ContinuationStatement := by
  classical
  intro n w q d J L _ _ A out tree hn hdepth
  have ht : ∀ j v, ∃ (w : ℕ) (B : QuantumAlgorithm n w (2 * d + 1)),
      ∀ x, B.acceptProb x = if (tree j v).eval x then 1 else 0 := by
    intro j v
    obtain ⟨w₀, B₀, hB₀⟩ := tree_algorithm (tree j v) hn (hdepth j v)
    obtain ⟨w₁, B₁, hB₁⟩ := one_more_query B₀
    exact ⟨w₁, B₁, fun x => (hB₁ x).trans (hB₀ x)⟩
  choose v B hB using ht
  have hc := fun j => bind_acceptance (A j) (fun s => v j (out j s))
    (fun s => B j (out j s))
  choose W C hC using hc
  obtain ⟨W', C', hC'⟩ := common_acceptance J W C
  rw [Nat.add_assoc]
  refine ⟨W', C', ?_⟩
  intro j x
  rw [hC', hC]
  simp [massExpect, hB, ite_mul]

end Submission.Obl.Quartic__addressed_comparisons
