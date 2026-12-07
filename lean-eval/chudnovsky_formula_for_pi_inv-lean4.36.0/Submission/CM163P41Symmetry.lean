import Submission.CM163CanonicalP41

set_option warningAsError false

noncomputable section

namespace CM163EliminationCertificate

open Degree41Analytic
open CM163EliminationSparseData CM163SparsePolynomial

def transposeRowData (j : Nat) : SparseIntPolynomial →
    SparseBivariatePolynomial
  | [] => []
  | (i, c) :: p =>
      bivariateAddFast (sparseMonomialData j i c) (transposeRowData j p)

def transposeDataAux : Nat → SparseBivariatePolynomial →
    SparseBivariatePolynomial
  | _, [] => []
  | j, p :: ps =>
      bivariateAddFast (transposeRowData j p) (transposeDataAux (j + 1) ps)

def transposeData (p : SparseBivariatePolynomial) :
    SparseBivariatePolynomial := transposeDataAux 0 p

theorem q41Data_transpose : transposeData q41Data = q41Data := by
  decide +kernel

theorem r41Data_transpose : transposeData r41Data = r41Data := by
  decide +kernel

theorem eval_transposeRowData (x y : ℂ) (j : Nat)
    (p : SparseIntPolynomial) :
    bivariateEval x y (transposeRowData j p) =
      x ^ j * sparseEval y p := by
  induction p with
  | nil => simp [transposeRowData, bivariateEval, sparseEval]
  | cons t p ih =>
      rcases t with ⟨i, c⟩
      rw [transposeRowData, bivariateEval_addFast,
        eval_sparseMonomialData, ih]
      simp only [sparseEval]
      ring

theorem eval_transposeDataAux (x y : ℂ) (j : Nat)
    (p : SparseBivariatePolynomial) :
    bivariateEval x y (transposeDataAux j p) =
      x ^ j * bivariateEval y x p := by
  induction p generalizing j with
  | nil => simp [transposeDataAux, bivariateEval]
  | cons p ps ih =>
      rw [transposeDataAux, bivariateEval_addFast,
        eval_transposeRowData, ih]
      simp only [bivariateEval, pow_succ]
      ring

theorem eval_transposeData (x y : ℂ) (p : SparseBivariatePolynomial) :
    bivariateEval x y (transposeData p) = bivariateEval y x p := by
  simpa [transposeData] using eval_transposeDataAux x y 0 p

theorem eval_q41Data_comm (x y : ℂ) :
    bivariateEval x y q41Data = bivariateEval y x q41Data := by
  have h := congrArg (bivariateEval x y) q41Data_transpose
  rw [eval_transposeData] at h
  exact h.symm

theorem eval_r41Data_comm (x y : ℂ) :
    bivariateEval x y r41Data = bivariateEval y x r41Data := by
  have h := congrArg (bivariateEval x y) r41Data_transpose
  rw [eval_transposeData] at h
  exact h.symm

theorem p41Value_comm (x y : ℂ) : p41Value x y = p41Value y x := by
  rw [p41Value_eq_sparseData, p41Value_eq_sparseData,
    eval_q41Data_comm x y, eval_r41Data_comm x y]
  ring

end CM163EliminationCertificate
