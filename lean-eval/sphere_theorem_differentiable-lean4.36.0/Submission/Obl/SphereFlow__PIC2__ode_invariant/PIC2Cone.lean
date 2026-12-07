import Submission.Obl.SphereFlow__PIC2__ode_invariant.ConeInvariant

namespace Submission.Obl.SphereFlow__PIC2__ode_invariant

open Set

abbrev Frame (n : ℕ) := Fin 4 → Fin n → ℝ

def OrthonormalFrame {n : ℕ} (e : Frame n) : Prop :=
  ∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0

noncomputable def eval4 {n : ℕ} (R : Tensor n) (u v w z : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * w k * z l

noncomputable def pic2Value {n : ℕ} (R : Tensor n) (e : Frame n) (a b : ℝ) : ℝ :=
  eval4 R (e 0) (e 2) (e 0) (e 2) + a ^ 2 * eval4 R (e 0) (e 3) (e 0) (e 3) +
  b ^ 2 * eval4 R (e 1) (e 2) (e 1) (e 2) +
  a ^ 2 * b ^ 2 * eval4 R (e 1) (e 3) (e 1) (e 3) -
  2 * a * b * eval4 R (e 0) (e 1) (e 2) (e 3)

def PIC2 {n : ℕ} (R : Tensor n) : Prop :=
  ∀ e : Frame n, OrthonormalFrame e → ∀ a b : ℝ,
    a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → 0 ≤ pic2Value R e a b

noncomputable def coordinateL {n : ℕ} (i j k l : Fin n) : Tensor n →L[ℝ] ℝ :=
  { toFun := fun R => R i j k l
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := by fun_prop }

lemma coordinateL_apply {n : ℕ} (R : Tensor n) (i j k l : Fin n) :
    coordinateL i j k l R = R i j k l := rfl

noncomputable def eval4L {n : ℕ} (u v w z : Fin n → ℝ) : Tensor n →L[ℝ] ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (u i * v j * w k * z l) • coordinateL i j k l

lemma eval4L_apply {n : ℕ} (R : Tensor n) (u v w z : Fin n → ℝ) :
    eval4L u v w z R = eval4 R u v w z := by
  simp only [eval4L, eval4, sum_apply,
    smul_apply, smul_eq_mul, coordinateL_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

noncomputable def pic2L {n : ℕ} (e : Frame n) (a b : ℝ) : Tensor n →L[ℝ] ℝ :=
  eval4L (e 0) (e 2) (e 0) (e 2) + a ^ 2 • eval4L (e 0) (e 3) (e 0) (e 3) +
  b ^ 2 • eval4L (e 1) (e 2) (e 1) (e 2) +
  (a ^ 2 * b ^ 2) • eval4L (e 1) (e 3) (e 1) (e 3) -
  (2 * a * b) • eval4L (e 0) (e 1) (e 2) (e 3)

lemma pic2L_apply {n : ℕ} (R : Tensor n) (e : Frame n) (a b : ℝ) :
    pic2L e a b R = pic2Value R e a b := by
  simp [pic2L, pic2Value, eval4L_apply]

lemma isClosed_orthonormalFrames (n : ℕ) : IsClosed {e : Frame n | OrthonormalFrame e} := by
  have heq : {e : Frame n | OrthonormalFrame e} =
      ⋂ a : Fin 4, ⋂ b : Fin 4, {e | ∑ i, e a i * e b i = if a = b then 1 else 0} := by
    ext e
    simp [OrthonormalFrame]
  rw [heq]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) continuous_const

lemma OrthonormalFrame.norm_le_one {n : ℕ} {e : Frame n} (he : OrthonormalFrame e) :
    ‖e‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hsum := he a a
  simp only [ite_true] at hsum
  have hbound : e a i * e a i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (e a i - 1), sq_nonneg (e a i + 1)]

lemma isCompact_orthonormalFrames (n : ℕ) : IsCompact {e : Frame n | OrthonormalFrame e} := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_orthonormalFrames n, ?_⟩
  apply (show Bornology.IsBounded (Metric.closedBall (0 : Frame n) 1) from
    Metric.isBounded_closedBall).subset
  intro e he
  simpa only [Metric.mem_closedBall, dist_zero_right] using he.norm_le_one

noncomputable def pic2Forms (n : ℕ) : Set (Tensor n →L[ℝ] ℝ) :=
  (fun p : Frame n × ℝ × ℝ => pic2L p.1 p.2.1 p.2.2) ''
    ({e : Frame n | OrthonormalFrame e} ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))

lemma isCompact_pic2Forms (n : ℕ) : IsCompact (pic2Forms n) := by
  apply ((isCompact_orthonormalFrames n).prod (isCompact_Icc.prod isCompact_Icc)).image
  unfold pic2L eval4L
  fun_prop

lemma pic2_iff_forms {n : ℕ} (R : Tensor n) :
    PIC2 R ↔ ∀ f ∈ pic2Forms n, 0 ≤ f R := by
  constructor
  · rintro h f ⟨⟨e, a, b⟩, ⟨he, ha, hb⟩, rfl⟩
    simpa only [pic2L_apply] using h e he a b ha hb
  · intro h e he a b ha hb
    exact (pic2L_apply R e a b) ▸ h _ ⟨(e, a, b), ⟨he, ha, hb⟩, rfl⟩

/-- The constant-curvature tensor with sectional curvature one. -/
noncomputable def roundTensor (n : ℕ) : Tensor n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
  (if i = l then 1 else 0) * (if j = k then 1 else 0)

lemma algebraic_roundTensor (n : ℕ) : Algebraic (roundTensor n) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j k l <;>
    simp only [roundTensor, eq_comm] <;> ring

lemma eval4_roundTensor {n : ℕ} (u v w z : Fin n → ℝ) :
    eval4 (roundTensor n) u v w z =
      (∑ i, u i * w i) * (∑ j, v j * z j) -
      (∑ i, u i * z i) * (∑ j, v j * w j) := by
  have hmul (f g : Fin n → ℝ) :
      (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  simp only [eval4, roundTensor, sub_mul, ite_mul, mul_ite, zero_mul, mul_zero, one_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [hmul, hmul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

lemma pic2Value_roundTensor {n : ℕ} {e : Frame n} (he : OrthonormalFrame e) (a b : ℝ) :
    pic2Value (roundTensor n) e a b = (1 + a ^ 2) * (1 + b ^ 2) := by
  unfold OrthonormalFrame at he
  simp only [pic2Value, eval4_roundTensor, he]
  norm_num
  ring

lemma roundTensor_interior (n : ℕ) :
    ∀ f ∈ pic2Forms n, 1 ≤ f (roundTensor n) := by
  rintro f ⟨⟨e, a, b⟩, ⟨he, ha, hb⟩, rfl⟩
  rw [pic2L_apply, pic2Value_roundTensor he]
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg a) (sq_nonneg b)]

end Submission.Obl.SphereFlow__PIC2__ode_invariant
