import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Basic

namespace Submission.Obl.SphereFlow__PIC__null_inplane_sum

open Finset
open Submission.Obl.SphereFlow__PIC2__flat_extension_model

noncomputable def standard (R : Tensor 4) : ℝ :=
  R 0 2 0 2 + R 0 3 0 3 + R 1 2 1 2 + R 1 3 1 3 - 2 * R 0 1 2 3

noncomputable def first (R : Tensor 4) : ℝ :=
  R 0 1 0 2 + R 0 1 3 1 + R 2 3 0 2 + R 2 3 3 1

noncomputable def second (R : Tensor 4) : ℝ :=
  R 0 1 0 3 + R 0 1 1 2 + R 2 3 0 3 + R 2 3 1 2

noncomputable def residual (R : Tensor 4) (p q : Fin 4) : ℝ :=
  (R 0 p 0 q + R 1 p 1 q) * (R 2 p 2 q + R 3 p 3 q) -
  R 0 1 p q * R 2 3 p q -
  (R 0 p 2 q + R 1 p 3 q) * (R 2 p 0 q + R 3 p 1 q) -
  (R 0 p 3 q - R 1 p 2 q) * (R 3 p 0 q - R 2 p 1 q)

variable {R : Tensor 4}

theorem skew_last (h : Algebraic R) (i j k l : Fin 4) : R i j k l = -R i j l k := by
  rw [h.2.1 i j k l, h.1 k l i j, h.2.1 l k i j]

theorem diagonal_left (h : Algebraic R) (i k l : Fin 4) : R i i k l = 0 := by
  linarith [h.1 i i k l]

theorem diagonal_right (h : Algebraic R) (i j k : Fin 4) : R i j k k = 0 := by
  linarith [skew_last h i j k k]

theorem sort_left (h : Algebraic R) (i j k l : Fin 4) (hij : j < i) :
    R i j k l = -R j i k l := h.1 i j k l

theorem sort_right (h : Algebraic R) (i j k l : Fin 4) (hkl : l < k) :
    R i j k l = -R i j l k := skew_last h i j k l

theorem sort_pair (h : Algebraic R) (i j k l : Fin 4)
    (hij : 4 * k.val + l.val < 4 * i.val + j.val) :
    R i j k l = R k l i j + 0 := by simpa using h.2.1 i j k l

/-- The sole independent Bianchi relation in the four-plane. -/
theorem bianchi_four (h : Algebraic R) : R 0 2 1 3 = R 0 1 2 3 + R 0 3 1 2 := by
  have hb := h.2.2 0 1 2 3
  have hp := h.2.1 1 2 0 3
  have hs := h.1 2 0 1 3
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The sixteen-term identity underlying the four-plane contraction. -/
theorem residual_identity (h : Algebraic R) :
    (∑ p, ∑ q, residual R p q) =
      (R 0 1 0 1 + R 2 3 2 3 + 2 * R 0 1 2 3) * standard R -
        first R ^ 2 - second R ^ 2 := by
  simp [residual, standard, first, second, Fin.sum_univ_succ,
    diagonal_left h, diagonal_right h, sort_left h, sort_right h, sort_pair h]
  rw [bianchi_four h]
  ring

end Submission.Obl.SphereFlow__PIC__null_inplane_sum
