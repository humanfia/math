import Mathlib

open  Real Equiv Polynomial Filter Topology MvPolynomial Matrix

/--
Suppose $A,B,C,D$ are $n \times n$ matrices with entries in a field $F$, satisfying the conditions that $AB^T$ and $CD^T$ are symmetric and $AD^T - BC^T = I$. Here $I$ is the $n \times n$ identity matrix, and if $M$ is an $n \times n$ matrix, $M^T$ is its transpose. Prove that $A^T D - C^T B = I$.
-/
theorem putnam_1986_b6
(n : ℕ)
(npos : n > 0)
(F : Type*) [Field F]
(A B C D : Matrix (Fin n) (Fin n) F)
(hsymm : IsSymm (A * Bᵀ) ∧ IsSymm (C * Dᵀ))
(hid : A * Dᵀ - B * Cᵀ = 1)
: (Aᵀ * D - Cᵀ * B = 1) :=
by
  classical
  have _npos : n > 0 := npos
  have hAB : B * Aᵀ = A * Bᵀ := by
    simpa [Matrix.transpose_mul] using hsymm.1.eq
  have hCD : D * Cᵀ = C * Dᵀ := by
    simpa [Matrix.transpose_mul] using hsymm.2.eq
  have hidT : D * Aᵀ - C * Bᵀ = 1 := by
    have h := congrArg Matrix.transpose hid
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using h
  have hM : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) F := by
    rw [SymplecticGroup.mem_iff]
    rw [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul]
    rw [Matrix.fromBlocks_inj]
    constructor
    · rw [hAB]
      simp
    constructor
    · calc
        B * Cᵀ + -(A * Dᵀ) = -(A * Dᵀ - B * Cᵀ) := by abel
        _ = -1 := by rw [hid]
    constructor
    · simpa [sub_eq_add_neg] using hidT
    · rw [hCD]
      simp
  have hM' :
      (Matrix.fromBlocks A B C D)ᵀ * Matrix.J (Fin n) F *
          Matrix.fromBlocks A B C D = Matrix.J (Fin n) F :=
    (SymplecticGroup.mem_iff'.mp hM)
  have htop : Cᵀ * B - Aᵀ * D = -1 := by
    simpa [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, sub_eq_add_neg]
      using congrArg Matrix.toBlocks₁₂ hM'
  have htop_neg := congrArg Neg.neg htop
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htop_neg
