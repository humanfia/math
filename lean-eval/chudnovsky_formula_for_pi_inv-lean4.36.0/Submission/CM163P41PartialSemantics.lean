import Submission.CM163P41DifferentialAlgebra

set_option warningAsError false

noncomputable section

open MvPolynomial

namespace CM163Certificate

open Degree41Analytic Degree41Certificate

theorem pderiv_two (axis : Fin 2) :
    MvPolynomial.pderiv axis (2 : MvPolynomial (Fin 2) Int) = 0 := by
  simpa only [show (2 : MvPolynomial (Fin 2) Int) =
      MvPolynomial.C (2 : Int) by norm_num]
    using (MvPolynomial.pderiv_C (i := axis) (a := (2 : Int)))

theorem eval_qD_nil {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) Q41Half =
      pairEval x y (qD []) := by
  simpa [iteratedPDeriv] using eval_qD hy hpair ([] : List (Fin 2))

theorem eval_rD_nil {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) R41Half =
      pairEval x y (rD []) := by
  simpa [iteratedPDeriv] using eval_rD hy hpair ([] : List (Fin 2))

theorem eval_qD_singleton {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axis : Fin 2) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (MvPolynomial.pderiv axis Q41Half) =
      pairEval x y (qD [axis]) := by
  simpa [iteratedPDeriv] using eval_qD hy hpair [axis]

theorem eval_rD_singleton {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (axis : Fin 2) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (MvPolynomial.pderiv axis R41Half) =
      pairEval x y (rD [axis]) := by
  simpa [iteratedPDeriv] using eval_rD hy hpair [axis]

theorem eval_qD_pair {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (outer inner : Fin 2) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (MvPolynomial.pderiv outer (MvPolynomial.pderiv inner Q41Half)) =
      pairEval x y (qD [outer, inner]) := by
  simpa [iteratedPDeriv] using eval_qD hy hpair [outer, inner]

theorem eval_rD_pair {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0)
    (outer inner : Fin 2) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        (MvPolynomial.pderiv outer (MvPolynomial.pderiv inner R41Half)) =
      pairEval x y (rD [outer, inner]) := by
  simpa [iteratedPDeriv] using eval_rD hy hpair [outer, inner]

theorem eval_p41PartialX {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        p41PartialX = pairEval x y p41PartialXVec := by
  rw [p41PartialX, P41_eq_preimage]
  simp only [P41Preimage, map_sub, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow]
  rw [eval_qD_nil hy hpair, eval_qD_singleton hy hpair,
    eval_rD_nil hy hpair, eval_rD_singleton hy hpair]
  simp only [x41, y41, MvPolynomial.eval₂_X, complexVariable,
    p41PartialXVec, pairEval_sub, pairEval_scale,
    pairEval_add, pairEval_mul hy hpair, pairSquare,
    pairProduct3, pairEval_X, pairEval_Y]
  simp [MvPolynomial.pderiv_X]
  ring

theorem eval_p41PartialY {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        p41PartialY = pairEval x y p41PartialYVec := by
  rw [p41PartialY, P41_eq_preimage]
  simp only [P41Preimage, map_sub, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow]
  rw [eval_qD_nil hy hpair, eval_qD_singleton hy hpair,
    eval_rD_nil hy hpair, eval_rD_singleton hy hpair]
  simp only [x41, y41, MvPolynomial.eval₂_X, complexVariable,
    p41PartialYVec, pairEval_sub, pairEval_scale,
    pairEval_add, pairEval_mul hy hpair, pairSquare,
    pairProduct3, pairEval_X, pairEval_Y]
  simp [MvPolynomial.pderiv_X]
  ring

theorem eval_p41PartialXX {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        p41PartialXX = pairEval x y p41PartialXXVec := by
  rw [p41PartialXX, p41PartialX, P41_eq_preimage]
  simp only [P41Preimage, map_sub, map_add,
    MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow]
  rw [eval_qD_nil hy hpair, eval_qD_singleton hy hpair 0,
    eval_qD_pair hy hpair 0 0, eval_rD_nil hy hpair,
    eval_rD_singleton hy hpair 0, eval_rD_pair hy hpair 0 0]
  simp only [x41, y41, MvPolynomial.eval₂_X, complexVariable,
    p41PartialXXVec, pairEval_sub, pairEval_scale,
    pairEval_add, pairEval_mul hy hpair, pairSquare,
    pairProduct3, pairEval_X, pairEval_Y]
  simp [MvPolynomial.pderiv_X, pderiv_two]
  ring

theorem eval_p41PartialXY {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        p41PartialXY = pairEval x y p41PartialXYVec := by
  rw [p41PartialXY, p41PartialX, P41_eq_preimage]
  simp only [P41Preimage, map_sub, map_add,
    MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow]
  rw [eval_qD_nil hy hpair, eval_qD_singleton hy hpair 0,
    eval_qD_singleton hy hpair 1, eval_qD_pair hy hpair 1 0,
    eval_rD_nil hy hpair, eval_rD_singleton hy hpair 0,
    eval_rD_singleton hy hpair 1, eval_rD_pair hy hpair 1 0]
  simp only [x41, y41, MvPolynomial.eval₂_X, complexVariable,
    p41PartialXYVec, pairEval_sub, pairEval_scale,
    pairEval_add, pairEval_mul hy hpair, pairSquare,
    pairProduct3, pairEval_X, pairEval_Y]
  simp [MvPolynomial.pderiv_X, pderiv_two]
  ring

theorem eval_p41PartialYY {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y)
        p41PartialYY = pairEval x y p41PartialYYVec := by
  rw [p41PartialYY, p41PartialY, P41_eq_preimage]
  simp only [P41Preimage, map_sub, map_add,
    MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow]
  rw [eval_qD_nil hy hpair, eval_qD_singleton hy hpair 1,
    eval_qD_pair hy hpair 1 1, eval_rD_nil hy hpair,
    eval_rD_singleton hy hpair 1, eval_rD_pair hy hpair 1 1]
  simp only [x41, y41, MvPolynomial.eval₂_X, complexVariable,
    p41PartialYYVec, pairEval_sub, pairEval_scale,
    pairEval_add, pairEval_mul hy hpair, pairSquare,
    pairProduct3, pairEval_X, pairEval_Y]
  simp [MvPolynomial.pderiv_X, pderiv_two]
  ring

end CM163Certificate
