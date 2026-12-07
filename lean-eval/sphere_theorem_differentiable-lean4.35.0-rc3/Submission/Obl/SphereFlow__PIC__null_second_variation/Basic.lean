import Mathlib

/-!
# Basic definitions for the second variation of isotropic curvature

`Rm R x y z u` evaluates a four-tensor on four vectors, in exactly the form used by the frozen
statement. We record multilinearity and the algebraic curvature symmetries for `Rm`.
-/

namespace Submission.Obl.SphereFlow__PIC__null_second_variation

open Finset

variable {n : ℕ}

/-- Evaluation of a four-tensor on four vectors. -/
def Rm (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x y z u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * x i * y j * z k * u l

/-- The algebraic curvature tensor symmetries, as in the frozen statement. -/
def Alg (R : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧
    ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

/-- Orthonormality of a four-frame, as in the frozen statement. -/
def ON (e : Fin 4 → Fin n → ℝ) : Prop :=
  ∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0

/-- The isotropic expression of a four-frame. -/
def isoF (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin 4 → Fin n → ℝ) : ℝ :=
  Rm R (x 0) (x 2) (x 0) (x 2) + Rm R (x 0) (x 3) (x 0) (x 3) + Rm R (x 1) (x 2) (x 1) (x 2) +
    Rm R (x 1) (x 3) (x 1) (x 3) - 2 * Rm R (x 0) (x 1) (x 2) (x 3)

/-- The second variation quadratic form, in the shape of the frozen statement. -/
def Hform (R : Fin n → Fin n → Fin n → Fin n → ℝ) (e w : Fin 4 → Fin n → ℝ) : ℝ :=
  Rm R (e 2) (w 0) (e 2) (w 0) + Rm R (e 3) (w 0) (e 3) (w 0) + Rm R (e 2) (w 1) (e 2) (w 1) +
    Rm R (e 3) (w 1) (e 3) (w 1) + Rm R (e 0) (w 2) (e 0) (w 2) + Rm R (e 1) (w 2) (e 1) (w 2) +
    Rm R (e 0) (w 3) (e 0) (w 3) + Rm R (e 1) (w 3) (e 1) (w 3) -
    2 * (Rm R (e 2) (w 0) (e 0) (w 2) + Rm R (e 3) (w 0) (e 1) (w 2) +
      Rm R (e 2) (w 1) (e 0) (w 3) + Rm R (e 3) (w 1) (e 1) (w 3)) -
    2 * (Rm R (e 3) (w 0) (e 0) (w 3) - Rm R (e 2) (w 0) (e 1) (w 3) -
      Rm R (e 3) (w 1) (e 0) (w 2) + Rm R (e 2) (w 1) (e 1) (w 2)) -
    2 * Rm R (e 2) (e 3) (w 0) (w 1) - 2 * Rm R (e 0) (e 1) (w 2) (w 3)

/-- The six terms quadratic in the variation of one evaluation. -/
def Q2t (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x1 x2 x3 x4 y1 y2 y3 y4 : Fin n → ℝ) : ℝ :=
  Rm R y1 y2 x3 x4 + Rm R y1 x2 y3 x4 + Rm R y1 x2 x3 y4 + Rm R x1 y2 y3 x4 +
    Rm R x1 y2 x3 y4 + Rm R x1 x2 y3 y4

/-- The four terms linear in the variation of one evaluation. -/
def D1t (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x1 x2 x3 x4 z1 z2 z3 z4 : Fin n → ℝ) : ℝ :=
  Rm R z1 x2 x3 x4 + Rm R x1 z2 x3 x4 + Rm R x1 x2 z3 x4 + Rm R x1 x2 x3 z4

/-- The second-order part of `isoF R (x + s y)`. -/
def Q2 (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x y : Fin 4 → Fin n → ℝ) : ℝ :=
  Q2t R (x 0) (x 2) (x 0) (x 2) (y 0) (y 2) (y 0) (y 2) +
    Q2t R (x 0) (x 3) (x 0) (x 3) (y 0) (y 3) (y 0) (y 3) +
    Q2t R (x 1) (x 2) (x 1) (x 2) (y 1) (y 2) (y 1) (y 2) +
    Q2t R (x 1) (x 3) (x 1) (x 3) (y 1) (y 3) (y 1) (y 3) -
    2 * Q2t R (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)

/-- The first-order part of `isoF R (x + s z)`. -/
def Df (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x z : Fin 4 → Fin n → ℝ) : ℝ :=
  D1t R (x 0) (x 2) (x 0) (x 2) (z 0) (z 2) (z 0) (z 2) +
    D1t R (x 0) (x 3) (x 0) (x 3) (z 0) (z 3) (z 0) (z 3) +
    D1t R (x 1) (x 2) (x 1) (x 2) (z 1) (z 2) (z 1) (z 2) +
    D1t R (x 1) (x 3) (x 1) (x 3) (z 1) (z 3) (z 1) (z 3) -
    2 * D1t R (x 0) (x 1) (x 2) (x 3) (z 0) (z 1) (z 2) (z 3)

section Multilinear

variable (R : Fin n → Fin n → Fin n → Fin n → ℝ) (x x' y y' z z' u u' : Fin n → ℝ) (c : ℝ)

lemma Rm_add1 : Rm R (x + x') y z u = Rm R x y z u + Rm R x' y z u := by
  simp only [Rm, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma Rm_add2 : Rm R x (y + y') z u = Rm R x y z u + Rm R x y' z u := by
  simp only [Rm, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma Rm_add3 : Rm R x y (z + z') u = Rm R x y z u + Rm R x y z' u := by
  simp only [Rm, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma Rm_add4 : Rm R x y z (u + u') = Rm R x y z u + Rm R x y z u' := by
  simp only [Rm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Rm_smul1 : Rm R (c • x) y z u = c * Rm R x y z u := by
  simp only [Rm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma Rm_smul2 : Rm R x (c • y) z u = c * Rm R x y z u := by
  simp only [Rm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma Rm_smul3 : Rm R x y (c • z) u = c * Rm R x y z u := by
  simp only [Rm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma Rm_smul4 : Rm R x y z (c • u) = c * Rm R x y z u := by
  simp only [Rm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma Rm_neg1 : Rm R (-x) y z u = -Rm R x y z u := by
  rw [← neg_one_smul ℝ x, Rm_smul1]; ring

lemma Rm_neg2 : Rm R x (-y) z u = -Rm R x y z u := by
  rw [← neg_one_smul ℝ y, Rm_smul2]; ring

lemma Rm_neg3 : Rm R x y (-z) u = -Rm R x y z u := by
  rw [← neg_one_smul ℝ z, Rm_smul3]; ring

lemma Rm_neg4 : Rm R x y z (-u) = -Rm R x y z u := by
  rw [← neg_one_smul ℝ u, Rm_smul4]; ring

lemma Rm_sub1 : Rm R (x - x') y z u = Rm R x y z u - Rm R x' y z u := by
  rw [sub_eq_add_neg, Rm_add1, Rm_neg1]; ring

lemma Rm_sub2 : Rm R x (y - y') z u = Rm R x y z u - Rm R x y' z u := by
  rw [sub_eq_add_neg, Rm_add2, Rm_neg2]; ring

lemma Rm_sub3 : Rm R x y (z - z') u = Rm R x y z u - Rm R x y z' u := by
  rw [sub_eq_add_neg, Rm_add3, Rm_neg3]; ring

lemma Rm_sub4 : Rm R x y z (u - u') = Rm R x y z u - Rm R x y z u' := by
  rw [sub_eq_add_neg, Rm_add4, Rm_neg4]; ring

end Multilinear

section Symmetry

variable {R : Fin n → Fin n → Fin n → Fin n → ℝ}

/-- Reorder a four-fold sum: the last two indices go first. -/
lemma sum4_swap_pairs (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- Move the third index of a three-fold sum to the front. -/
lemma sum3_rot1 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  calc ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ k, ∑ j, f i j k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, f i j k := Finset.sum_comm

/-- Move the first index of a three-fold sum to the back. -/
lemma sum3_rot2 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
  calc ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, f i j k := Finset.sum_congr rfl fun j _ => Finset.sum_comm

lemma Rm_skew12 (hR : Alg R) (x y z u : Fin n → ℝ) : Rm R x y z u = -Rm R y x z u := by
  unfold Rm
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hR.1 i j k l]; ring

lemma Rm_pair (hR : Alg R) (x y z u : Fin n → ℝ) : Rm R x y z u = Rm R z u x y := by
  unfold Rm
  rw [sum4_swap_pairs (fun i j k l => R i j k l * z i * u j * x k * y l)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hR.2.1 k l i j]; ring

lemma Rm_skew34 (hR : Alg R) (x y z u : Fin n → ℝ) : Rm R x y z u = -Rm R x y u z := by
  rw [Rm_pair hR, Rm_skew12 hR, Rm_pair hR u z x y]

lemma Rm_bianchi (hR : Alg R) (x y z u : Fin n → ℝ) :
    Rm R x y z u + Rm R y z x u + Rm R z x y u = 0 := by
  unfold Rm
  rw [sum3_rot1 (fun i j k => ∑ l, R i j k l * y i * z j * x k * u l),
    sum3_rot2 (fun i j k => ∑ l, R i j k l * z i * x j * y k * u l)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ => ?_
  have h := hR.2.2 a b c l
  linear_combination (x a * y b * z c * u l) * h

end Symmetry

end Submission.Obl.SphereFlow__PIC__null_second_variation
