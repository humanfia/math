import Submission.Obl.Quantum__subinput_lift.SubinputLift

set_option autoImplicit false

theorem Submission.Quantum.subinput_lift :
    ∀ (n N w q : ℕ) (J : Type) [Fintype J]
      (A : QueryComplexity.QuantumAlgorithm N w q) (addr : J → Fin N → Fin n),
      1 ≤ n → 1 ≤ N →
      ∃ (W : ℕ) (B : J → QueryComplexity.QuantumAlgorithm n W q),
        (∀ (j : J) (x : Fin n → Bool),
          (B j).acceptProb x = A.acceptProb (fun i => x (addr j i))) ∧
        (∀ (j : J) (x : Fin n → Bool),
          (∑ z, Complex.normSq ((B j).finalState x z)) = 1) :=
  Submission.Obl.Quantum__subinput_lift.sameCostSubinput
