import Mathlib

open scoped BigOperators

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

abbrev CurvatureArray (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

noncomputable def tensorPair {n : ℕ} (R S : CurvatureArray n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * S i j k l

noncomputable def ricciArray {n : ℕ} (R : CurvatureArray n) (i j : Fin n) : ℝ :=
  ∑ k, R i k j k

noncomputable def metricWedge {n : ℕ} (H : Fin n → Fin n → ℝ) : CurvatureArray n :=
  fun i j k l => H i k * (if j = l then 1 else 0) - H i l * (if j = k then 1 else 0) -
    H j k * (if i = l then 1 else 0) + H j l * (if i = k then 1 else 0)

theorem tensorPair_symm {n : ℕ} (R S : CurvatureArray n) : tensorPair R S = tensorPair S R := by
  simp only [tensorPair, mul_comm]

theorem tensorPair_self_nonneg {n : ℕ} (R : CurvatureArray n) : 0 ≤ tensorPair R R := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg (fun l _ => mul_self_nonneg (R i j k l))

theorem tensorPair_sub_right {n : ℕ} (R S U : CurvatureArray n) :
    tensorPair R (S - U) = tensorPair R S - tensorPair R U := by
  simp only [tensorPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem tensorPair_add_right {n : ℕ} (R S U : CurvatureArray n) :
    tensorPair R (S + U) = tensorPair R S + tensorPair R U := by
  simp only [tensorPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem tensorPair_smul_right {n : ℕ} (R S : CurvatureArray n) (c : ℝ) :
    tensorPair R (c • S) = c * tensorPair R S := by
  simp only [tensorPair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum]

theorem tensorPair_sub_self {n : ℕ} (R S : CurvatureArray n) (c : ℝ) :
    tensorPair (R - c • S) (R - c • S) =
      tensorPair R R - 2 * c * tensorPair R S + c ^ 2 * tensorPair S S := by
  rw [tensorPair_sub_right, tensorPair_smul_right,
    tensorPair_symm (R - c • S) R, tensorPair_sub_right, tensorPair_smul_right,
    tensorPair_symm (R - c • S) S, tensorPair_sub_right, tensorPair_smul_right,
    tensorPair_symm S R]
  ring

/-- The Kulkarni--Nomizu map with the Euclidean metric is four times
the adjoint of Ricci contraction for the full component inner product. -/
theorem tensorPair_metricWedge {n : ℕ} (R : CurvatureArray n)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (H : Fin n → Fin n → ℝ) :
    tensorPair R (metricWedge H) = 4 * ∑ i, ∑ j, ricciArray R i j * H i j := by
  classical
  have h1 : (∑ i, ∑ j, ∑ k, R i j k j * H i k) =
      ∑ i, ∑ k, ricciArray R i k * H i k := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [ricciArray, Finset.sum_mul]
  have h2 : (∑ i, ∑ j, ∑ l, R i j j l * H i l) =
      -(∑ i, ∑ k, ricciArray R i k * H i k) := by
    calc
      _ = ∑ i, ∑ j, ∑ l, -(R i j l j * H i l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [hlast i j j l, neg_mul]
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [h1]
  have h3 : (∑ i, ∑ j, ∑ k, R i j k i * H j k) =
      -(∑ i, ∑ k, ricciArray R i k * H i k) := by
    calc
      _ = ∑ i, ∑ j, ∑ k, -(R j i k i * H j k) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [hfirst i j k i, neg_mul]
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm, h1]
  have h4 : (∑ i, ∑ j, ∑ l, R i j i l * H j l) =
      ∑ i, ∑ k, ricciArray R i k * H i k := by
    have heq (i j l : Fin n) : R i j i l = R j i l i := by
      rw [hfirst i j i l, hlast j i i l, neg_neg]
    calc
      _ = ∑ i, ∑ j, ∑ l, R j i l i * H j l := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [heq i j l]
      _ = _ := by rw [Finset.sum_comm, h1]
  simp only [tensorPair, metricWedge, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1, h2, h3, h4]
  ring

theorem ricciArray_metricWedge {n : ℕ} (H : Fin n → Fin n → ℝ) (i j : Fin n) :
    ricciArray (metricWedge H) i j =
      ((n : ℝ) - 2) * H i j + (∑ k, H k k) * (if i = j then 1 else 0) := by
  classical
  simp only [ricciArray, metricWedge, ite_true, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul]
  split_ifs <;> (try simp only [Finset.sum_const_zero]) <;> ring

theorem tensorPair_metricWedge_self {n : ℕ} (H : Fin n → Fin n → ℝ) :
    tensorPair (metricWedge H) (metricWedge H) =
      4 * ((n : ℝ) - 2) * (∑ i, ∑ j, H i j * H i j) + 4 * (∑ i, H i i) ^ 2 := by
  classical
  have hfirst (i j k l : Fin n) : metricWedge H i j k l = -metricWedge H j i k l := by
    dsimp [metricWedge]
    ring
  have hlast (i j k l : Fin n) : metricWedge H i j k l = -metricWedge H i j l k := by
    dsimp [metricWedge]
    ring
  rw [tensorPair_metricWedge _ hfirst hlast]
  simp only [ricciArray_metricWedge, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The sharp trace-free Ricci contraction estimate. This is the algebraic
spectral gap used in near-round curvature pinching. -/
theorem tracefree_ricci_norm_bound {n : ℕ} (hn : 3 ≤ n) (R : CurvatureArray n)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (htrace : ∑ i, ricciArray R i i = 0) :
    4 * (∑ i, ∑ j, ricciArray R i j * ricciArray R i j) ≤
      ((n : ℝ) - 2) * tensorPair R R := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have h := tensorPair_self_nonneg (R - ((n : ℝ) - 2)⁻¹ • metricWedge (ricciArray R))
  rw [tensorPair_sub_self, tensorPair_metricWedge R hfirst hlast,
    tensorPair_metricWedge_self, htrace] at h
  have hc : tensorPair R R - 2 * ((n : ℝ) - 2)⁻¹ *
      (4 * ∑ i, ∑ j, ricciArray R i j * ricciArray R i j) +
      ((n : ℝ) - 2)⁻¹ ^ 2 *
        (4 * ((n : ℝ) - 2) * (∑ i, ∑ j, ricciArray R i j * ricciArray R i j) +
          4 * (0 : ℝ) ^ 2) =
      tensorPair R R - (4 * ∑ i, ∑ j, ricciArray R i j * ricciArray R i j) /
        ((n : ℝ) - 2) := by field_simp; ring
  rw [hc] at h
  have hle : (4 * ∑ i, ∑ j, ricciArray R i j * ricciArray R i j) / ((n : ℝ) - 2) ≤
      tensorPair R R := by linarith
  simpa only [mul_comm] using (div_le_iff₀ hn2).mp hle

/-- The linearized round-curvature reaction on trace-free curvature has
growth at most `4 (n-2) c` for its squared norm. -/
theorem tracefree_linear_reaction_bound {n : ℕ} (hn : 3 ≤ n)
    (R : CurvatureArray n) (c : ℝ) (hc : 0 ≤ c)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (htrace : ∑ i, ricciArray R i i = 0) :
    2 * tensorPair R ((2 * c) • metricWedge (ricciArray R)) ≤
      4 * ((n : ℝ) - 2) * c * tensorPair R R := by
  rw [tensorPair_smul_right, tensorPair_metricWedge R hfirst hlast]
  have h := mul_le_mul_of_nonneg_left
    (tracefree_ricci_norm_bound hn R hfirst hlast htrace) (by positivity : 0 ≤ 4 * c)
  nlinarith only [h]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
