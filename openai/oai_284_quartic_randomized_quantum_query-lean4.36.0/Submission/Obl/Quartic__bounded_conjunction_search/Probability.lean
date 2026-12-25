import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Quartic__bounded_conjunction_search

open QueryComplexity

private theorem normSq_sum_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) = dotProduct (star v) v := by
  simp [dotProduct, Complex.normSq_eq_conj_mul_self]

theorem unitary_normSq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ i, Complex.normSq (Matrix.mulVec (U : Matrix ι ι ℂ) v i) =
      ∑ i, Complex.normSq (v i) := by
  apply Complex.ofReal_injective
  rw [normSq_sum_eq_dot, normSq_sum_eq_dot, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hU : (U : Matrix ι ι ℂ).conjTranspose * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using U.2.1
  rw [hU]
  simp

private def flipEquiv {n w : ℕ} (x : Fin n → Bool) : QBasis n w ≃ QBasis n w where
  toFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  invFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  left_inv s := by rcases s with ⟨i, b, z⟩; simp
  right_inv s := by rcases s with ⟨i, b, z⟩; simp

private theorem oracle_mulVec {n w : ℕ} (x : Fin n → Bool) (v : QBasis n w → ℂ)
    (s : QBasis n w) :
    Matrix.mulVec (oracle x) v s = v (flipEquiv x s) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (flipEquiv x s)]
  · simp [oracle, flipEquiv]
  · intro b hb hne
    have hflip : s ≠ flipEquiv x b := by
      intro h
      have hh : flipEquiv x s = b := by
        simpa [flipEquiv] using congrArg (flipEquiv x) h
      exact hne hh.symm
    simp [oracle, show s ≠ (b.1, xor b.2.1 (x b.1), b.2.2) from hflip]
  · simp

private theorem oracle_normSq_sum {n w : ℕ} (x : Fin n → Bool)
    (v : QBasis n w → ℂ) :
    ∑ s, Complex.normSq (Matrix.mulVec (oracle x) v s) =
      ∑ s, Complex.normSq (v s) := by
  simp_rw [oracle_mulVec]
  exact (flipEquiv x).sum_comp (fun s => Complex.normSq (v s))

theorem finalState_normalized {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (x : Fin n → Bool) : ∑ s, Complex.normSq (A.finalState x s) = 1 := by
  have h : ∀ t, ∑ s, Complex.normSq (A.stateAfter x t s) = 1 := by
    intro t
    induction t with
    | zero =>
      simp only [QuantumAlgorithm.stateAfter, unitary_normSq_sum]
      classical
      simp [Pi.single_apply]
    | succ t ih =>
      simpa only [QuantumAlgorithm.stateAfter, unitary_normSq_sum, oracle_normSq_sum] using ih
  exact h q

def retag {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (accept : QBasis n w → Bool) : QuantumAlgorithm n w q where
  U := A.U
  init := A.init
  accept := accept

@[simp] theorem retag_accept {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (accept : QBasis n w → Bool) (s : QBasis n w) :
    (retag A accept).accept s = accept s := rfl

@[simp] theorem retag_stateAfter {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (accept : QBasis n w → Bool) (x : Fin n → Bool) (t : ℕ) :
    (retag A accept).stateAfter x t = A.stateAfter x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Matrix.mulVec (A.U (t + 1) : Matrix (QBasis n w) (QBasis n w) ℂ)
      (Matrix.mulVec (oracle x) ((retag A accept).stateAfter x t)) = _
    rw [ih]
    rfl

@[simp] theorem retag_finalState {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (accept : QBasis n w → Bool) (x : Fin n → Bool) :
    (retag A accept).finalState x = A.finalState x := retag_stateAfter A accept x q

theorem acceptProb_nonneg {n w q : ℕ} (A : QuantumAlgorithm n w q)
    (x : Fin n → Bool) : 0 ≤ A.acceptProb x := by
  unfold QuantumAlgorithm.acceptProb
  exact Finset.sum_nonneg fun s _ => by split; exact Complex.normSq_nonneg _; exact le_rfl

theorem complement_mass {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (P : ι → Prop) [DecidablePred P] (h : ∑ s, v s = 1) :
    (∑ s, if ¬ P s then v s else 0) = 1 - ∑ s, if P s then v s else 0 := by
  have hs : (∑ s, if ¬ P s then v s else 0) + (∑ s, if P s then v s else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← h]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hp : P s <;> simp [hp]
  linarith

theorem option_none_mass {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (v : ι → ℝ) (sample : ι → Option α) (hn : ∀ s, 0 ≤ v s)
    (hv : ∑ s, v s = 1) (hz : ∀ i, (∑ s, if sample s = some i then v s else 0) ≤ 0) :
    (∑ s, if sample s = none then v s else 0) = 1 := by
  have hzero : ∀ i, (∑ s, if sample s = some i then v s else 0) = 0 := by
    intro i
    exact le_antisymm (hz i) (Finset.sum_nonneg fun s _ => by split <;> simp [hn])
  have htotal : (∑ s, if sample s = none then v s else 0) +
      (∑ i, ∑ s, if sample s = some i then v s else 0) = 1 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← hv]
    apply Finset.sum_congr rfl
    intro s hs
    cases hsample : sample s with
    | none => simp
    | some i => simp
  simpa [hzero] using htotal

end Submission.Obl.Quartic__bounded_conjunction_search
