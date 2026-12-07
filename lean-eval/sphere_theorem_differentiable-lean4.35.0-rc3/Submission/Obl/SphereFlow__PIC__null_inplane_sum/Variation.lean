import Submission.Obl.SphereFlow__PIC__null_inplane_sum.Algebra

namespace Submission.Obl.SphereFlow__PIC__null_inplane_sum

open Finset
open Submission.Obl.SphereFlow__PIC2__flat_extension_model

noncomputable def evalDiff {n : ℕ} (R : Tensor n) (x y z w dx dy dz dw : Vec n) : ℝ :=
  eval R dx y z w + eval R x dy z w + eval R x y dz w + eval R x y z dw

theorem eval_hasDerivAt {n : ℕ} (R : Tensor n) (x y z w : ℝ → Vec n)
    (dx dy dz dw : Vec n) (a : ℝ)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (dx i) a)
    (hy : ∀ i, HasDerivAt (fun t => y t i) (dy i) a)
    (hz : ∀ i, HasDerivAt (fun t => z t i) (dz i) a)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (dw i) a) :
    HasDerivAt (fun t => eval R (x t) (y t) (z t) (w t))
      (evalDiff R (x a) (y a) (z a) (w a) dx dy dz dw) a := by
  convert HasDerivAt.fun_sum (fun i (_ : i ∈ univ) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ univ) =>
      HasDerivAt.fun_sum (fun k (_ : k ∈ univ) =>
        HasDerivAt.fun_sum (fun l (_ : l ∈ univ) =>
          ((((hasDerivAt_const a (R i j k l)).mul (hx i)).mul (hy j)).mul (hz k)).mul
            (hw l))))) using 1
  all_goals simp only [evalDiff, eval, Pi.mul_apply, zero_mul, zero_add, add_mul,
    Finset.sum_add_distrib]

noncomputable def isotropicDiff {n : ℕ} (R : Tensor n) (e d : Fin 4 → Vec n) : ℝ :=
  evalDiff R (e 0) (e 2) (e 0) (e 2) (d 0) (d 2) (d 0) (d 2) +
  evalDiff R (e 0) (e 3) (e 0) (e 3) (d 0) (d 3) (d 0) (d 3) +
  evalDiff R (e 1) (e 2) (e 1) (e 2) (d 1) (d 2) (d 1) (d 2) +
  evalDiff R (e 1) (e 3) (e 1) (e 3) (d 1) (d 3) (d 1) (d 3) -
  2 * evalDiff R (e 0) (e 1) (e 2) (e 3) (d 0) (d 1) (d 2) (d 3)

theorem isotropic_hasDerivAt {n : ℕ} (R : Tensor n) (e : ℝ → Fin 4 → Vec n)
    (d : Fin 4 → Vec n) (a : ℝ)
    (he : ∀ c i, HasDerivAt (fun t => e t c i) (d c i) a) :
    HasDerivAt (fun t => isotropic R (e t)) (isotropicDiff R (e a) d) a := by
  have h (i j k l : Fin 4) :=
    eval_hasDerivAt R (fun t => e t i) (fun t => e t j) (fun t => e t k) (fun t => e t l)
      (d i) (d j) (d k) (d l) a (he i) (he j) (he k) (he l)
  exact (((h 0 2 0 2).add (h 0 3 0 3)).add (h 1 2 1 2) |>.add (h 1 3 1 3)).sub
    ((h 0 1 2 3).const_mul 2)

/-- Rotate the middle two coordinate vectors. -/
noncomputable def rotation (t : ℝ) : Fin 4 → Vec 4 :=
  ![![1, 0, 0, 0], ![0, Real.cos t, Real.sin t, 0],
    ![0, -Real.sin t, Real.cos t, 0], ![0, 0, 0, 1]]

def velocity : Fin 4 → Vec 4 :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]

theorem rotation_ortho (t : ℝ) : Ortho (rotation t) := by
  intro c d
  fin_cases c <;> fin_cases d <;>
    simp [rotation, Fin.sum_univ_succ] <;> nlinarith [Real.sin_sq_add_cos_sq t]

theorem rotation_deriv (c i : Fin 4) :
    HasDerivAt (fun t => rotation t c i) (velocity c i) 0 := by
  fin_cases c <;> fin_cases i <;> dsimp [rotation, velocity]
  all_goals first
    | exact hasDerivAt_const 0 _
    | simpa using Real.hasDerivAt_cos 0
    | simpa using Real.hasDerivAt_sin 0
    | simpa using! (Real.hasDerivAt_sin 0).fun_neg

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rotation_initial (R : Tensor 4) : isotropic R (rotation 0) = standard R := by
  simp [isotropic, eval, rotation, standard, Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rotation_variation {R : Tensor 4} (h : Algebraic R) :
    isotropicDiff R (rotation 0) velocity = -2 * first R := by
  simp [isotropicDiff, evalDiff, eval, rotation, velocity, first, Fin.sum_univ_succ,
    diagonal_left h, diagonal_right h, sort_left h, sort_right h, sort_pair h]
  ring

theorem first_eq_zero {R : Tensor 4} (h : Algebraic R) (hpic : PIC R)
    (hzero : standard R = 0) : first R = 0 := by
  have hmin : IsLocalMin (fun t => isotropic R (rotation t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change isotropic R (rotation 0) ≤ isotropic R (rotation t)
    rw [rotation_initial, hzero]
    exact hpic _ (rotation_ortho t)
  have hd := isotropic_hasDerivAt R rotation velocity 0 rotation_deriv
  rw [rotation_variation h] at hd
  have hz := hmin.hasDerivAt_eq_zero hd
  linarith

/-- Use the same rotation after replacing the first pair by `(e₁, -e₀)`. -/
noncomputable def rotationTwo (t : ℝ) : Fin 4 → Vec 4 :=
  ![![0, 1, 0, 0], ![-Real.cos t, 0, Real.sin t, 0],
    ![Real.sin t, 0, Real.cos t, 0], ![0, 0, 0, 1]]

def velocityTwo : Fin 4 → Vec 4 :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]

theorem rotationTwo_ortho (t : ℝ) : Ortho (rotationTwo t) := by
  intro c d
  fin_cases c <;> fin_cases d <;>
    simp [rotationTwo, Fin.sum_univ_succ] <;> nlinarith [Real.sin_sq_add_cos_sq t]

theorem rotationTwo_deriv (c i : Fin 4) :
    HasDerivAt (fun t => rotationTwo t c i) (velocityTwo c i) 0 := by
  fin_cases c <;> fin_cases i <;> dsimp [rotationTwo, velocityTwo]
  all_goals first
    | exact hasDerivAt_const 0 _
    | simpa using Real.hasDerivAt_cos 0
    | simpa using Real.hasDerivAt_sin 0
    | simpa using! (Real.hasDerivAt_cos 0).fun_neg

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rotationTwo_initial {R : Tensor 4} (h : Algebraic R) :
    isotropic R (rotationTwo 0) = standard R := by
  simp [isotropic, eval, rotationTwo, standard, Fin.sum_univ_succ,
    diagonal_left h, diagonal_right h, sort_left h, sort_right h, sort_pair h]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rotationTwo_variation {R : Tensor 4} (h : Algebraic R) :
    isotropicDiff R (rotationTwo 0) velocityTwo = -2 * second R := by
  simp [isotropicDiff, evalDiff, eval, rotationTwo, velocityTwo, second, Fin.sum_univ_succ,
    diagonal_left h, diagonal_right h, sort_left h, sort_right h, sort_pair h]
  ring

theorem second_eq_zero {R : Tensor 4} (h : Algebraic R) (hpic : PIC R)
    (hzero : standard R = 0) : second R = 0 := by
  have hmin : IsLocalMin (fun t => isotropic R (rotationTwo t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change isotropic R (rotationTwo 0) ≤ isotropic R (rotationTwo t)
    rw [rotationTwo_initial h, hzero]
    exact hpic _ (rotationTwo_ortho t)
  have hd := isotropic_hasDerivAt R rotationTwo velocityTwo 0 rotationTwo_deriv
  rw [rotationTwo_variation h] at hd
  have hz := hmin.hasDerivAt_eq_zero hd
  linarith

end Submission.Obl.SphereFlow__PIC__null_inplane_sum
