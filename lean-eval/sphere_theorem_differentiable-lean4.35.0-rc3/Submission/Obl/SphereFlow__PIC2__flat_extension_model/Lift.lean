import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Basic

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

open Finset

def liftScale (a b : ℝ) : Fin 4 → ℝ := ![1, b, 1, a]

noncomputable def liftExtra (a b : ℝ) : Fin 4 → Vec 2 :=
  ![![0, 0], ![Real.sqrt (1 - b^2), 0], ![0, 0], ![0, Real.sqrt (1 - a^2)]]

noncomputable def liftFrame {n : ℕ} (e : Fin 4 → Vec n) (a b : ℝ) : Fin 4 → Vec (n+2) :=
  fun c => Fin.append (liftScale a b c • e c) (liftExtra a b c)

theorem dot_smul {n : ℕ} (x y : Vec n) (a b : ℝ) :
    (∑ i, (a • x) i * (b • y) i) = a * b * ∑ i, x i * y i := by
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem liftFrame_dot {n : ℕ} (e : Fin 4 → Vec n) (he : Ortho e)
    (a b : ℝ) (c d : Fin 4) :
    (∑ i, liftFrame e a b c i * liftFrame e a b d i) =
      liftScale a b c * liftScale a b d * (if c = d then 1 else 0) +
      liftExtra a b c 0 * liftExtra a b d 0 +
      liftExtra a b c 1 * liftExtra a b d 1 := by
  simp only [liftFrame, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [dot_smul, he, Fin.sum_univ_two]
  ring

theorem liftFrame_ortho {n : ℕ} (e : Fin 4 → Vec n) (he : Ortho e)
    (a b : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    Ortho (liftFrame e a b) := by
  have ha' : 0 ≤ 1 - a^2 := by nlinarith [ha.1, ha.2]
  have hb' : 0 ≤ 1 - b^2 := by nlinarith [hb.1, hb.2]
  have hsa := Real.sq_sqrt ha'
  have hsb := Real.sq_sqrt hb'
  intro c d
  rw [liftFrame_dot e he]
  fin_cases c <;> fin_cases d <;> norm_num [liftScale, liftExtra] <;> nlinarith

theorem eval_liftFrame {n : ℕ} (R : Tensor n) (e : Fin 4 → Vec n)
    (a b : ℝ) (c d s t : Fin 4) :
    eval (extend R) (liftFrame e a b c) (liftFrame e a b d)
      (liftFrame e a b s) (liftFrame e a b t) =
      liftScale a b c * liftScale a b d * liftScale a b s * liftScale a b t *
        eval R (e c) (e d) (e s) (e t) := by
  rw [eval_extend]
  simp only [liftFrame, Fin.append_left]
  exact eval_smul _ _ _ _ _ _ _ _ _

theorem isotropic_liftFrame {n : ℕ} (R : Tensor n) (e : Fin 4 → Vec n) (a b : ℝ) :
    isotropic (extend R) (liftFrame e a b) = weighted R e a b := by
  simp only [isotropic, weighted, eval_liftFrame, liftScale, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem pic2_of_extend_pic {n : ℕ} (R : Tensor n) (h : PIC (extend R)) : PIC2 R := by
  intro e he a b ha hb
  rw [← isotropic_liftFrame]
  exact h _ (liftFrame_ortho e he a b ha hb)

theorem exists_lift {n : ℕ} (e : Fin 4 → Vec n) (he : Ortho e) (a b : ℝ)
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ f : Fin 4 → Vec (n+2), Ortho f ∧ ∀ R : Tensor n,
      isotropic (extension n R) f = weighted R e a b :=
  ⟨liftFrame e a b, liftFrame_ortho e he a b ha hb, fun R => isotropic_liftFrame R e a b⟩

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
