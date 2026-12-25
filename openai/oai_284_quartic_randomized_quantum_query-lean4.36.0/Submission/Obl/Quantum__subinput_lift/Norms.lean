/- Original workspace helpers from o004, by x0013 and x0024. -/

import ChallengeDeps

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open Matrix

/-- Total squared amplitude in a finite computational basis. -/
def mass {α : Type*} [Fintype α] (v : α → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

theorem mass_nonneg {α : Type*} [Fintype α] (v : α → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem mass_eq_dotProduct {α : Type*} [Fintype α] (v : α → ℂ) :
    (mass v : ℂ) = star v ⬝ᵥ v := by
  simp only [mass, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    dotProduct, Pi.star_apply, Complex.star_def]

theorem mass_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (v : α → ℂ) :
    mass ((U : Matrix α α ℂ) *ᵥ v) = mass v := by
  apply Complex.ofReal_injective
  rw [mass_eq_dotProduct, mass_eq_dotProduct, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  change (star v ᵥ* (star (U : Matrix α α ℂ) * (U : Matrix α α ℂ))) ⬝ᵥ v = _
  rw [U.prop.1, Matrix.vecMul_one]

def oraclePerm {n w : ℕ} (x : Fin n → Bool) : Equiv.Perm (QueryComplexity.QBasis n w) where
  toFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  invFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  left_inv s := by
    rcases s with ⟨i, b, z⟩
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv s := by
    rcases s with ⟨i, b, z⟩
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem oracle_mulVec {n w : ℕ} (x : Fin n → Bool)
    (v : QueryComplexity.QBasis n w → ℂ) :
    (QueryComplexity.oracle x) *ᵥ v = v ∘ oraclePerm x := by
  funext s
  change (∑ j, (if s = oraclePerm x j then (1 : ℂ) else 0) * v j) = _
  have heq : ∀ j, s = oraclePerm x j ↔ j = oraclePerm x s := by
    intro j
    constructor
    · intro h
      rw [h]
      exact (oraclePerm x).left_inv j |>.symm
    · intro h
      rw [h]
      exact (oraclePerm x).right_inv s |>.symm
  simp_rw [heq]
  simp

theorem mass_oracle {n w : ℕ} (x : Fin n → Bool)
    (v : QueryComplexity.QBasis n w → ℂ) :
    mass ((QueryComplexity.oracle x) *ᵥ v) = mass v := by
  rw [oracle_mulVec]
  exact Equiv.sum_comp (oraclePerm x) (fun s => Complex.normSq (v s))

theorem mass_single {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    mass (Pi.single i (1 : ℂ)) = 1 := by
  simp [mass, Pi.single_apply]

theorem stateAfter_mass {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) (t : ℕ) : mass (A.stateAfter x t) = 1 := by
  induction t with
  | zero =>
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, mass_unitary, mass_single]
  | succ t ih =>
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, mass_unitary, mass_oracle, ih]

theorem finalState_mass {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) : mass (A.finalState x) = 1 :=
  stateAfter_mass A x q

/-- Probability of an arbitrary set of computational-basis outcomes. -/
def eventMass {α : Type*} [Fintype α] (v : α → ℂ) (p : α → Prop) : ℝ := by
  classical
  exact ∑ i, if p i then Complex.normSq (v i) else 0

theorem eventMass_nonneg {α : Type*} [Fintype α]
    (v : α → ℂ) (p : α → Prop) : 0 ≤ eventMass v p := by
  classical
  exact Finset.sum_nonneg fun _ _ => by
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl

theorem eventMass_le_mass {α : Type*} [Fintype α]
    (v : α → ℂ) (p : α → Prop) : eventMass v p ≤ mass v := by
  classical
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact Complex.normSq_nonneg _

theorem eventMass_mono {α : Type*} [Fintype α]
    (v : α → ℂ) {p q : α → Prop} (hpq : ∀ i, p i → q i) :
    eventMass v p ≤ eventMass v q := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : p i
  · simp [hp, hpq i hp]
  · simp only [hp, if_false]
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl

theorem eventMass_compl {α : Type*} [Fintype α]
    (v : α → ℂ) (p : α → Prop) :
    eventMass v (fun i => ¬ p i) = mass v - eventMass v p := by
  classical
  rw [eventMass, mass, eventMass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : p i <;> simp [hp]

theorem eventMass_union_le {α : Type*} [Fintype α]
    (v : α → ℂ) (p q : α → Prop) :
    eventMass v (fun i => p i ∨ q i) ≤ eventMass v p + eventMass v q := by
  classical
  rw [eventMass, eventMass, eventMass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : p i <;> by_cases hq : q i <;>
    simp [hp, hq, Complex.normSq_nonneg]

theorem normSq_le_mass {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℂ) (i : α) : Complex.normSq (v i) ≤ mass v :=
  Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem acceptProb_eq_eventMass {n w q : ℕ}
    (A : QueryComplexity.QuantumAlgorithm n w q) (x : Fin n → Bool) :
    A.acceptProb x = eventMass (A.finalState x) (fun s => A.accept s = true) := by
  classical
  unfold QueryComplexity.QuantumAlgorithm.acceptProb eventMass
  apply Finset.sum_congr rfl
  intro s _
  cases h : A.accept s <;> simp [h]

theorem acceptProb_nonneg {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) : 0 ≤ A.acceptProb x := by
  rw [acceptProb_eq_eventMass]
  exact eventMass_nonneg _ _

theorem acceptProb_le_one {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) : A.acceptProb x ≤ 1 := by
  rw [acceptProb_eq_eventMass]
  exact (eventMass_le_mass _ _).trans (le_of_eq (finalState_mass A x))

end Submission.Obl.Quantum__subinput_lift
