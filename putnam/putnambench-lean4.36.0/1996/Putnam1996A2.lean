import Mathlib

open Metric

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def putnam_1996_a2_rot90 (v : Plane) : Plane := !₂[-v 1, v 0]

private lemma putnam_1996_a2_inner_rot90_self (v : Plane) :
    inner ℝ (putnam_1996_a2_rot90 v) v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1996_a2_rot90, dotProduct, Fin.sum_univ_two]
  ring

private lemma putnam_1996_a2_norm_rot90 (v : Plane) :
    ‖putnam_1996_a2_rot90 v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [putnam_1996_a2_rot90, Fin.sum_univ_two]
  ring

private lemma putnam_1996_a2_norm_inv_smul_self {v : Plane} (hv : v ≠ 0) :
    ‖(‖v‖)⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  field_simp [norm_ne_zero_iff.mpr hv]

private lemma putnam_1996_a2_norm_inv_smul_rot90 {v : Plane} (hv : v ≠ 0) :
    ‖(‖v‖)⁻¹ • putnam_1996_a2_rot90 v‖ = 1 := by
  rw [norm_smul, putnam_1996_a2_norm_rot90, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  field_simp [norm_ne_zero_iff.mpr hv]

private lemma putnam_1996_a2_inner_unit_rot90 {v : Plane} :
    inner ℝ ((‖v‖)⁻¹ • v) ((‖v‖)⁻¹ • putnam_1996_a2_rot90 v) = 0 := by
  rw [real_inner_smul_left, real_inner_smul_right]
  have h : inner ℝ v (putnam_1996_a2_rot90 v) = 0 := by
    simpa [real_inner_comm] using putnam_1996_a2_inner_rot90_self v
  rw [h]
  ring

private lemma putnam_1996_a2_norm_sq_smul_add_smul_of_orthogonal
    {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : inner ℝ u n = 0) (a b : ℝ) :
    ‖a • u + b • n‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real]
  simp [norm_smul, hu, hn, real_inner_smul_left, real_inner_smul_right, hun,
    Real.norm_eq_abs, sq_abs]

private lemma putnam_1996_a2_alpha_sq_le_one {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    (r - 2 / r) ^ 2 ≤ 1 := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one h1
  have ht1 : 1 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have ht4 : r ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 - r)]
  have hprod : (r ^ 2 - 1) * (r ^ 2 - 4) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr ht4)
  have hsq : (r ^ 2 - 2) ^ 2 ≤ r ^ 2 := by nlinarith
  rw [show r - 2 / r = (r ^ 2 - 2) / r by field_simp [hrpos.ne']]
  rw [div_pow]
  have hsq' : (r ^ 2 - 2) ^ 2 ≤ 1 * r ^ 2 := by simpa using hsq
  exact (div_le_iff₀ (sq_pos_of_pos hrpos)).2 hsq'

private lemma putnam_1996_a2_exists_norms_midpoint_eq_of_norm_between {v : Plane}
    (h1 : 1 ≤ ‖v‖) (h2 : ‖v‖ ≤ 2) :
    ∃ a b : Plane, ‖a‖ = 1 ∧ ‖b‖ = 3 ∧ midpoint ℝ a b = v := by
  let r : ℝ := ‖v‖
  have hrpos : 0 < r := by
    dsimp [r]
    exact lt_of_lt_of_le zero_lt_one h1
  have hv : v ≠ 0 := norm_pos_iff.mp (by simpa [r] using hrpos)
  let u : Plane := r⁻¹ • v
  let n : Plane := r⁻¹ • putnam_1996_a2_rot90 v
  let alpha : ℝ := r - 2 / r
  let beta : ℝ := Real.sqrt (1 - alpha ^ 2)
  let a : Plane := alpha • u + beta • n
  let b : Plane := (2 * r - alpha) • u + (-beta) • n
  have hu : ‖u‖ = 1 := by
    simpa [u, r] using putnam_1996_a2_norm_inv_smul_self hv
  have hn : ‖n‖ = 1 := by
    simpa [n, r] using putnam_1996_a2_norm_inv_smul_rot90 hv
  have hun : inner ℝ u n = 0 := by
    simpa [u, n, r] using (putnam_1996_a2_inner_unit_rot90 (v := v))
  have halpha_sq : alpha ^ 2 ≤ 1 := by
    dsimp [alpha, r]
    exact putnam_1996_a2_alpha_sq_le_one h1 h2
  have hbeta_sq : beta ^ 2 = 1 - alpha ^ 2 := by
    dsimp [beta]
    rw [Real.sq_sqrt (sub_nonneg.mpr halpha_sq)]
  have ha : ‖a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [show ‖a‖ ^ 2 = alpha ^ 2 + beta ^ 2 by
      simpa [a] using
        putnam_1996_a2_norm_sq_smul_add_smul_of_orthogonal hu hn hun alpha beta]
    rw [hbeta_sq]
    ring
  have hb : ‖b‖ = 3 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).mp
    rw [show ‖b‖ ^ 2 = (2 * r - alpha) ^ 2 + (-beta) ^ 2 by
      simpa [b] using putnam_1996_a2_norm_sq_smul_add_smul_of_orthogonal hu hn hun
        (2 * r - alpha) (-beta)]
    rw [neg_sq, hbeta_sq]
    dsimp [alpha]
    field_simp [hrpos.ne']
    ring
  have hab : a + b = (2 : ℝ) • v := by
    have hab_u : a + b = (2 * r) • u := by
      dsimp [a, b]
      module
    rw [hab_u]
    dsimp [u]
    rw [smul_smul]
    field_simp [hrpos.ne']
  have hmid : midpoint ℝ a b = v := by
    rw [midpoint_eq_smul_add, hab]
    simp [invOf_eq_inv]
  exact ⟨a, b, ha, hb, hmid⟩

private lemma putnam_1996_a2_midpoint_dist_eq_half_norm_add (X Y O1 O2 : Plane) :
    dist (midpoint ℝ X Y) (midpoint ℝ O1 O2) = ‖(X - O1) + (Y - O2)‖ / 2 := by
  rw [dist_eq_norm_vsub Plane, midpoint_vsub_midpoint, midpoint_eq_smul_add]
  simp only [vsub_eq_sub, invOf_eq_inv, div_eq_inv_mul]
  rw [norm_smul]
  norm_num [Real.norm_eq_abs, mul_comm]

abbrev putnam_1996_a2_solution : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun O1 O2 : EuclideanSpace ℝ (Fin 2) =>
    {p : EuclideanSpace ℝ (Fin 2) |
      dist p (midpoint ℝ O1 O2) ≥ 1 ∧ dist p (midpoint ℝ O1 O2) ≤ 2}
/--
Let $C_1$ and $C_2$ be circles whose centers are $10$ units apart, and whose radii are $1$ and $3$. Find, with proof, the locus of all points $M$ for which there exist points $X$ on $C_1$ and $Y$ on $C_2$ such that $M$ is the midpoint of the line segment $XY$.
-/
theorem putnam_1996_a2
(O1 O2 : EuclideanSpace ℝ (Fin 2))
(C1 C2 : Set (EuclideanSpace ℝ (Fin 2)))
(hC1 : C1 = sphere O1 1)
(hC2 : C2 = sphere O2 3)
(hO1O2 : dist O1 O2 = 10)
: {M : EuclideanSpace ℝ (Fin 2) | ∃ X Y, X ∈ C1 ∧ Y ∈ C2 ∧ M = midpoint ℝ X Y} = putnam_1996_a2_solution O1 O2 :=
by
  have : (0 : ℝ) ≤ 10 := by
    rw [← hO1O2]
    exact dist_nonneg
  ext M
  constructor
  · rintro ⟨X, Y, hX, hY, hM⟩
    subst M
    have hXdist : dist X O1 = 1 := by
      simpa [hC1, dist_eq_norm] using hX
    have hYdist : dist Y O2 = 3 := by
      simpa [hC2, dist_eq_norm] using hY
    constructor
    · have hXnorm : ‖X - O1‖ = 1 := by
        simpa [dist_eq_norm] using hXdist
      have hYnorm : ‖Y - O2‖ = 3 := by
        simpa [dist_eq_norm] using hYdist
      have hsum : 2 ≤ ‖(X - O1) + (Y - O2)‖ := by
        have h := abs_norm_sub_norm_le (Y - O2) (-(X - O1))
        have hleft : |‖Y - O2‖ - ‖-(X - O1)‖| = 2 := by
          rw [hYnorm, norm_neg, hXnorm]
          norm_num
        have hvec : (Y - O2) - (-(X - O1)) = (X - O1) + (Y - O2) := by
          abel
        rw [hleft, hvec] at h
        exact h
      rw [putnam_1996_a2_midpoint_dist_eq_half_norm_add]
      linarith
    · have hle := dist_midpoint_midpoint_le X Y O1 O2
      nlinarith
  · intro hM
    let c : Plane := midpoint ℝ O1 O2
    let v : Plane := M -ᵥ c
    have hv1 : 1 ≤ ‖v‖ := by
      simpa [v, c, dist_eq_norm_vsub Plane] using hM.1
    have hv2 : ‖v‖ ≤ 2 := by
      simpa [v, c, dist_eq_norm_vsub Plane] using hM.2
    rcases putnam_1996_a2_exists_norms_midpoint_eq_of_norm_between hv1 hv2 with
      ⟨a, b, ha, hb, hmid⟩
    let X : Plane := a +ᵥ O1
    let Y : Plane := b +ᵥ O2
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · rw [hC1]
      change dist X O1 = 1
      rw [dist_eq_norm_vsub Plane]
      simpa [X] using ha
    · rw [hC2]
      change dist Y O2 = 3
      rw [dist_eq_norm_vsub Plane]
      simpa [Y] using hb
    · simpa [X, Y, c, v, hmid] using
        (midpoint_vadd_midpoint (R := ℝ) a b O1 O2)
