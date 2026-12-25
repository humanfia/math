/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QITBench.Base

/-!
# Partial-SWAP marginal splitter

Both qubit systems use `Fin 2` as their fixed computational-basis label type.
Consequently, the same matrix `rho.matrix` represents the input state on `B`
and the corresponding state on `A`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QITFormalized

open QITBench

noncomputable section

/-- There is one global two-qubit unitary which, for every input qubit density
operator `rho`, splits the state information equally between the two output
marginals. -/
theorem exists_partialSWAP_marginalSplitter :
    ∃ V : CMatrix (Prod (Fin 2) (Fin 2)),
      (Matrix.conjTranspose V * V = 1 ∧
        V * Matrix.conjTranspose V = 1) ∧
      ∀ rho : State (Fin 2),
        partialTraceA
            (V *
              Matrix.kronecker
                ((1 / 2 : ℂ) • (1 : CMatrix (Fin 2)))
                rho.matrix *
              Matrix.conjTranspose V) =
            (1 / 2 : ℂ) • rho.matrix +
              (1 / 4 : ℂ) • (1 : CMatrix (Fin 2)) ∧
        partialTraceB
            (V *
              Matrix.kronecker
                ((1 / 2 : ℂ) • (1 : CMatrix (Fin 2)))
                rho.matrix *
              Matrix.conjTranspose V) =
            (1 / 2 : ℂ) • rho.matrix +
              (1 / 4 : ℂ) • (1 : CMatrix (Fin 2)) := (by
  let V : CMatrix (Fin 2 × Fin 2) := fun x y =>
    (if x = y then (1 + Complex.I) / 2 else 0) +
    (if x = (y.2, y.1) then (1 - Complex.I) / 2 else 0)
  refine ⟨V, ?_, ?_⟩
  · constructor <;> apply Matrix.ext <;> intro x y <;>
      obtain ⟨i, j⟩ := x <;> obtain ⟨k, l⟩ := y <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;>
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [V, Complex.star_def] <;>
      ring_nf <;> norm_num [Complex.I_sq] <;> ring
  · intro rho
    have htrace : rho.matrix 0 0 + rho.matrix 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using rho.trace_eq_one
    have h11 : rho.matrix 1 1 = 1 - rho.matrix 0 0 := by
      linear_combination htrace
    constructor
    · apply Matrix.ext
      intro j j'
      simp only [partialTraceA, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      fin_cases j <;> fin_cases j' <;>
        simp [V, Complex.star_def, h11] <;>
        ring_nf <;> norm_num [Complex.I_sq] <;> ring
    · apply Matrix.ext
      intro i i'
      simp only [partialTraceB, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      fin_cases i <;> fin_cases i' <;>
        simp [V, Complex.star_def, h11] <;>
        ring_nf <;> norm_num [Complex.I_sq] <;> ring
  )

end

end QITFormalized
