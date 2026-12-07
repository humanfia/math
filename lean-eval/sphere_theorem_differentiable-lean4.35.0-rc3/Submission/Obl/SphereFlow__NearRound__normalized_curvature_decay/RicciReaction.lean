import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientPoint

open Finset

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
namespace GradPoint

variable {n : ℕ}

noncomputable def idMatrix (n : ℕ) : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0

noncomputable def curvaturePair (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (X Y : Fin n → Fin n → ℝ) : ℝ := ∑ j, ∑ k, ∑ i, ∑ l, R i j k l * X j k * Y i l

lemma curvaturePair_sub_left (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (X Y Z : Fin n → Fin n → ℝ) : curvaturePair R (X - Y) Z = curvaturePair R X Z - curvaturePair R Y Z := by
  simp only [curvaturePair, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

lemma curvaturePair_sub_right (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (X Y Z : Fin n → Fin n → ℝ) : curvaturePair R X (Y - Z) = curvaturePair R X Y - curvaturePair R X Z := by
  simp only [curvaturePair, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma curvaturePair_smul_left (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (X Y : Fin n → Fin n → ℝ) (c : ℝ) : curvaturePair R (c • X) Y = c * curvaturePair R X Y := by
  simp only [curvaturePair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_assoc, ← mul_sum]

lemma curvaturePair_smul_right (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (X Y : Fin n → Fin n → ℝ) (c : ℝ) : curvaturePair R X (c • Y) = c * curvaturePair R X Y := by
  simp only [curvaturePair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum]

lemma curvaturePair_id_right (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (Rc X : Fin n → Fin n → ℝ) (htrace : ∀ j k, ∑ i, R i j k i = Rc j k) :
    curvaturePair R X (idMatrix n) = ∑ j, ∑ k, Rc j k * X j k := by
  simp only [curvaturePair, idMatrix, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true, ← sum_mul, htrace]

lemma curvaturePair_id_left (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (Rc X : Fin n → Fin n → ℝ) (htrace : ∀ i l, ∑ j, R i j j l = Rc i l) :
    curvaturePair R (idMatrix n) X = ∑ i, ∑ l, Rc i l * X i l := by
  simp only [curvaturePair, idMatrix, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← sum_mul, htrace]

lemma curvaturePair_tracefree (hn : 0 < n)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (Rc : Fin n → Fin n → ℝ)
    (hright : ∀ j k, ∑ i, R i j k i = Rc j k)
    (hleft : ∀ i l, ∑ j, R i j j l = Rc i l) :
    4 * curvaturePair R Rc Rc - 4 / n * sc Rc * nn Rc =
      4 * curvaturePair R (Rt Rc) (Rt Rc) + 4 / n * sc Rc * nn (Rt Rc) := by
  have htf : Rt Rc = Rc - (sc Rc / n) • idMatrix n := rfl
  have hri : curvaturePair R Rc (idMatrix n) = nn Rc := by
    rw [curvaturePair_id_right R Rc Rc hright]
    simp only [nn, pow_two]
  have hir : curvaturePair R (idMatrix n) Rc = nn Rc := by
    rw [curvaturePair_id_left R Rc Rc hleft]
    simp only [nn, pow_two]
  have hii : curvaturePair R (idMatrix n) (idMatrix n) = sc Rc := by
    rw [curvaturePair_id_right R Rc (idMatrix n) hright]
    simp [idMatrix, sc]
  rw [rt_sq hn Rc, htf, curvaturePair_sub_left, curvaturePair_sub_right,
    curvaturePair_smul_right, curvaturePair_smul_left, curvaturePair_sub_right,
    curvaturePair_smul_right, hri, hir, hii]
  ring

/-- A component bound controls the curvature action on every symmetric two-tensor. -/
lemma curvaturePair_bound
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (X : Fin n → Fin n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hR : ∀ i j k l, |R i j k l| ≤ L) :
    curvaturePair R X X ≤ (n : ℝ) ^ 2 * L * nn X := by
  have hterm (j k i l : Fin n) :
      R i j k l * X j k * X i l ≤ L / 2 * (X j k ^ 2 + X i l ^ 2) := by
    have hprod := mul_le_mul_of_nonneg_right (hR i j k l)
      (show 0 ≤ |X j k| * |X i l| by positivity)
    have hsq := sq_nonneg (|X j k| - |X i l|)
    simp only [sub_sq, sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hL
    have hself := le_abs_self (R i j k l * X j k * X i l)
    rw [abs_mul, abs_mul] at hself
    nlinarith
  calc
    curvaturePair R X X ≤ ∑ j, ∑ k, ∑ i, ∑ l, L / 2 * (X j k ^ 2 + X i l ^ 2) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun i _ => sum_le_sum fun l _ => hterm j k i l
    _ = (n : ℝ) ^ 2 * L * nn X := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, nn]
      ring

/-- Tracefree Ricci reaction estimate in every positive dimension. -/
lemma reaction_tracefree (hn : 0 < n)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (Rc : Fin n → Fin n → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ sc Rc)
    (hright : ∀ j k, ∑ i, R i j k i = Rc j k)
    (hleft : ∀ i l, ∑ j, R i j j l = Rc i l)
    (hR : ∀ i j k l, |R i j k l| ≤ K * sc Rc) :
    4 * curvaturePair R Rc Rc - 4 / n * sc Rc * nn Rc ≤
      (4 * (n : ℝ) ^ 2 * K + 4) * sc Rc * (nn Rc - sc Rc ^ 2 / n) := by
  rw [curvaturePair_tracefree hn R Rc hright hleft]
  have hbound := curvaturePair_bound R (Rt Rc) (mul_nonneg hK hS) hR
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : (4 : ℝ) / n ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hnn : 0 ≤ nn (Rt Rc) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hscale := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hS hnn)
  rw [rt_sq hn Rc] at *
  nlinarith

end GradPoint
end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
