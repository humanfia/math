/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.Registers

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open Matrix

abbrev RegisterBasis (n : ℕ) (α : Type*) := Fin n × Bool × α

/-- Standard bit query, with a workspace indexed by any finite type. -/
def registerOraclePerm {n : ℕ} {α : Type*} (x : Fin n → Bool) :
    Equiv.Perm (RegisterBasis n α) where
  toFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  invFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  left_inv s := by
    rcases s with ⟨i, b, z⟩
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv s := by
    rcases s with ⟨i, b, z⟩
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- A standard-bit query algorithm before choosing names `Fin w` for workspace states. -/
structure RegisterAlgorithm (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (q : ℕ) where
  U : ℕ → Matrix.unitaryGroup (RegisterBasis n α) ℂ
  init : RegisterBasis n α
  accept : RegisterBasis n α → Bool

namespace RegisterAlgorithm

variable {n q : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

def stateAfter (A : RegisterAlgorithm n α q) (x : Fin n → Bool) :
    ℕ → (RegisterBasis n α → ℂ)
  | 0 => (A.U 0 : Matrix _ _ ℂ) *ᵥ Pi.single A.init 1
  | t + 1 => (A.U (t + 1) : Matrix _ _ ℂ) *ᵥ
      (stateAfter A x t ∘ registerOraclePerm x)

def basisEquiv : RegisterBasis n α ≃ QueryComplexity.QBasis n (Fintype.card α) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin α))

/-- Compiling a finite workspace into `Fin w` changes no query counts. -/
def compile (A : RegisterAlgorithm n α q) :
    QueryComplexity.QuantumAlgorithm n (Fintype.card α) q where
  U t := relabelUnitary basisEquiv (A.U t)
  init := basisEquiv A.init
  accept s := A.accept (basisEquiv.symm s)

theorem compile_stateAfter (A : RegisterAlgorithm n α q) (x : Fin n → Bool) (t : ℕ) :
    (A.compile.stateAfter x t) = A.stateAfter x t ∘ basisEquiv.symm := by
  induction t with
  | zero =>
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, stateAfter]
    change ((relabelUnitary basisEquiv (A.U 0) : Matrix (QueryComplexity.QBasis n (Fintype.card α)) (QueryComplexity.QBasis n (Fintype.card α)) ℂ) *ᵥ
      Pi.single (basisEquiv A.init) 1) = _
    rw [relabelUnitary_mulVec]
    have hs : Pi.single (basisEquiv A.init) (1 : ℂ) ∘ basisEquiv =
        Pi.single A.init 1 := by
      funext s
      simp only [Function.comp_apply, Pi.single_apply, Equiv.apply_eq_iff_eq]
    rw [hs]
  | succ t ih =>
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, stateAfter, ih, oracle_mulVec]
    change ((relabelUnitary basisEquiv (A.U (t + 1)) : Matrix (QueryComplexity.QBasis n (Fintype.card α)) (QueryComplexity.QBasis n (Fintype.card α)) ℂ) *ᵥ _) = _
    rw [relabelUnitary_mulVec]
    have hc : (((A.stateAfter x t ∘ basisEquiv.symm) ∘ oraclePerm x) ∘ basisEquiv) =
        A.stateAfter x t ∘ registerOraclePerm x := by
      funext s
      rcases s with ⟨i, b, z⟩
      simp [basisEquiv, oraclePerm, registerOraclePerm]
    rw [hc]

theorem compile_finalState (A : RegisterAlgorithm n α q) (x : Fin n → Bool) :
    A.compile.finalState x = A.stateAfter x q ∘ basisEquiv.symm :=
  A.compile_stateAfter x q

theorem compile_acceptProb (A : RegisterAlgorithm n α q) (x : Fin n → Bool) :
    A.compile.acceptProb x =
      ∑ s, if A.accept s then Complex.normSq (A.stateAfter x q s) else 0 := by
  rw [QueryComplexity.QuantumAlgorithm.acceptProb, compile_finalState]
  exact Equiv.sum_comp basisEquiv.symm
    (fun s => if A.accept s then Complex.normSq (A.stateAfter x q s) else 0)

end RegisterAlgorithm

end Submission.Obl.Quantum__subinput_lift
