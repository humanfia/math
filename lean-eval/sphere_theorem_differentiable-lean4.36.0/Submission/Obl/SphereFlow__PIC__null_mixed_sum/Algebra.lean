import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Basic

namespace Submission.Obl.SphereFlow__PIC__null_mixed_sum

open Finset
open Submission.Obl.SphereFlow__PIC2__flat_extension_model

theorem right_skew {n : ℕ} (R : Tensor n) (hR : Algebraic R) (i j k l : Fin n) :
    R i j k l = -R i j l k := by
  rw [hR.2.1 i j k l, hR.1 k l i j, hR.2.1 l k i j]

theorem left_diag {n : ℕ} (R : Tensor n) (hR : Algebraic R) (i k l : Fin n) :
    R i i k l = 0 := by
  have h := hR.1 i i k l
  linarith

noncomputable def residual {n : ℕ} (R : Tensor n) (r : Fin 4 → Fin n)
    (p q : Fin n) : ℝ :=
  (R (r 0) p (r 0) q + R (r 1) p (r 1) q) *
    (R (r 2) p (r 2) q + R (r 3) p (r 3) q) -
  R (r 0) (r 1) p q * R (r 2) (r 3) p q -
  (R (r 0) p (r 2) q + R (r 1) p (r 3) q) *
    (R (r 2) p (r 0) q + R (r 3) p (r 1) q) -
  (R (r 0) p (r 3) q - R (r 1) p (r 2) q) *
    (R (r 3) p (r 0) q - R (r 2) p (r 1) q)

theorem residual_symm {n : ℕ} (R : Tensor n) (hR : Algebraic R)
    (r : Fin 4 → Fin n) (p q : Fin n) : residual R r p q = residual R r q p := by
  unfold residual
  conv_rhs =>
    rw [hR.2.1 (r 0) q (r 0) p, hR.2.1 (r 1) q (r 1) p,
      hR.2.1 (r 2) q (r 2) p, hR.2.1 (r 3) q (r 3) p,
      right_skew R hR (r 0) (r 1) q p, right_skew R hR (r 2) (r 3) q p,
      hR.2.1 (r 0) q (r 2) p, hR.2.1 (r 1) q (r 3) p,
      hR.2.1 (r 2) q (r 0) p, hR.2.1 (r 3) q (r 1) p,
      hR.2.1 (r 0) q (r 3) p, hR.2.1 (r 1) q (r 2) p,
      hR.2.1 (r 3) q (r 0) p, hR.2.1 (r 2) q (r 1) p]
  ring

theorem residual_four_sum {n : ℕ} (R : Tensor n) (hR : Algebraic R)
    (r : Fin 4 → Fin n) (q : Fin n)
    (h0 : -R (r 0) (r 2) (r 2) q - R (r 0) (r 3) (r 3) q +
      R (r 2) (r 3) (r 1) q = 0)
    (h1 : -R (r 1) (r 2) (r 2) q - R (r 1) (r 3) (r 3) q -
      R (r 2) (r 3) (r 0) q = 0)
    (h2 : R (r 0) (r 1) (r 3) q + R (r 0) (r 2) (r 0) q +
      R (r 1) (r 2) (r 1) q = 0)
    (h3 : -R (r 0) (r 1) (r 2) q + R (r 0) (r 3) (r 0) q +
      R (r 1) (r 3) (r 1) q = 0) :
    (∑ p : Fin 4, residual R r (r p) q) = 0 := by
  have hs10 := hR.1 (r 1) (r 0)
  have hs20 := hR.1 (r 2) (r 0)
  have hs30 := hR.1 (r 3) (r 0)
  have hs21 := hR.1 (r 2) (r 1)
  have hs31 := hR.1 (r 3) (r 1)
  have hs32 := hR.1 (r 3) (r 2)
  have b012 := hR.2.2 (r 0) (r 1) (r 2) q
  have b013 := hR.2.2 (r 0) (r 1) (r 3) q
  have b023 := hR.2.2 (r 0) (r 2) (r 3) q
  have b123 := hR.2.2 (r 1) (r 2) (r 3) q
  simp only [hs20, hs30, hs31] at b012 b013 b023 b123
  simp only [Fin.sum_univ_four, residual, left_diag R hR,
    hs10, hs20, hs30, hs21, hs31, hs32]
  linear_combination
    (R (r 0) (r 1) (r 0) q + R (r 2) (r 3) (r 0) q) * h1 -
    (R (r 0) (r 1) (r 1) q + R (r 2) (r 3) (r 1) q) * h0 +
    (R (r 0) (r 1) (r 2) q + R (r 2) (r 3) (r 2) q) * h3 -
    (R (r 0) (r 1) (r 3) q + R (r 2) (r 3) (r 3) q) * h2 +
    R (r 0) (r 1) (r 2) q * b012 + R (r 0) (r 1) (r 3) q * b013 +
    R (r 2) (r 3) (r 0) q * b023 + R (r 2) (r 3) (r 1) q * b123

end Submission.Obl.SphereFlow__PIC__null_mixed_sum
