import Submission.Obl.k4_general_parent_projected_layers.Caps
import Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.Grid

namespace Submission.Obl.k4_general_parent_projected_layers

open Set MeasureTheory
open Submission.Obl.k4_horizontal_supercritical_three_projections.Parent
open Submission.Lib.K4MovingMeshBoxes

noncomputable section

/-- Exactly the three base estimates stored by a true parent entry. -/
def baseFit (c : Fin 5 → ℝ) (K q g : ℝ) (b : Fin 6 → ℝ) (t : ℝ) : Prop :=
  |b 0 + t * b 3 - c 0 - t * c 1| ≤ K * q ∧
  |b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)| ≤ K * q * g ∧
  |b 4 - c 3 - c 4 * b 3| ≤ K * g

/-- Contact with one true entry bounds the transverse group slope. -/
theorem group_slope_center {c : Fin 5 → ℝ} {b : Fin 6 → ℝ}
    {K q g chi t : ℝ} {tag gamma : Fin 2 → ℤ}
    (hK : 1 ≤ K) (hg : 0 < g) (hc : 0 < chi) (hcg : chi ≤ g)
    (hc₄ : |c 4| ≤ K) (hf : baseFit c K q g b t)
    (hb : group b chi g tag gamma) :
    |(gamma 1 : ℝ) * g - (c 3 + c 4 * ((tag 0 : ℝ) * chi))| ≤ 8 * K ^ 2 * g := by
  have hbin := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hg (b 4)
  rw [hb.2.2.2, mul_comm g] at hbin
  have hmajor := (group_major hc hb).2
  have heq : (gamma 1 : ℝ) * g - (c 3 + c 4 * ((tag 0 : ℝ) * chi)) =
      ((gamma 1 : ℝ) * g - b 4) + (b 4 - c 3 - c 4 * b 3) +
        c 4 * (b 3 - (tag 0 : ℝ) * chi) := by ring
  rw [heq]
  calc
    _ ≤ |(gamma 1 : ℝ) * g - b 4| + |b 4 - c 3 - c 4 * b 3| +
        |c 4 * (b 3 - (tag 0 : ℝ) * chi)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ g + K * g + K * chi := by
      rw [abs_mul]
      exact add_le_add (add_le_add (by simpa only [abs_sub_comm] using hbin) hf.2.2)
        (mul_le_mul hc₄ hmajor (abs_nonneg _) (by linarith))
    _ ≤ 8 * K ^ 2 * g := by
      have hK0 : 0 ≤ K := by linarith
      have hKsq : K ≤ K ^ 2 := by nlinarith
      have hcg' := mul_le_mul_of_nonneg_left hcg hK0
      have hKg := mul_le_mul_of_nonneg_right hK hg.le
      have hKsqg := mul_le_mul_of_nonneg_right hKsq hg.le
      nlinarith

/-- The transverse intercept is determined up to O(K squared g), independently
of the packet's time length and of the fine major intercept mesh. -/
theorem group_intercept_center {c : Fin 5 → ℝ} {b : Fin 6 → ℝ}
    {K q g chi t : ℝ} {tag gamma : Fin 2 → ℤ}
    (hK : 1 ≤ K) (hq : q ≤ 1) (hg : 0 < g) (hc : 0 < chi) (hcg : chi ≤ g)
    (ht : t ∈ Icc (0 : ℝ) 1) (hc₄ : |c 4| ≤ K)
    (hf : baseFit c K q g b t) (hb : group b chi g tag gamma) :
    |(gamma 0 : ℝ) * g - (c 2 + c 4 * ((tag 1 : ℝ) * chi))| ≤ 8 * K ^ 2 * g := by
  have hK0 : 0 ≤ K := by linarith
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hbin := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hg (b 1)
  rw [hb.2.2.1, mul_comm g] at hbin
  have hmajor := (group_major hc hb).1
  have hraw : |b 1 - c 2 - c 4 * b 0| ≤ 2 * K * g := by
    have heq : b 1 - c 2 - c 4 * b 0 =
        (b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)) -
          t * (b 4 - c 3 - c 4 * b 3) := by ring
    rw [heq]
    calc
      _ ≤ |b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)| +
          |t * (b 4 - c 3 - c 4 * b 3)| := abs_sub _ _
      _ ≤ K * q * g + 1 * (K * g) := by
        rw [abs_mul]
        exact add_le_add hf.2.1 (mul_le_mul ht1 hf.2.2 (abs_nonneg _) zero_le_one)
      _ ≤ 2 * K * g := by nlinarith [mul_le_mul_of_nonneg_right hq (mul_nonneg hK0 hg.le)]
  have heq : (gamma 0 : ℝ) * g - (c 2 + c 4 * ((tag 1 : ℝ) * chi)) =
      ((gamma 0 : ℝ) * g - b 1) + (b 1 - c 2 - c 4 * b 0) +
        c 4 * (b 0 - (tag 1 : ℝ) * chi) := by ring
  rw [heq]
  calc
    _ ≤ |(gamma 0 : ℝ) * g - b 1| + |b 1 - c 2 - c 4 * b 0| +
        |c 4 * (b 0 - (tag 1 : ℝ) * chi)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ g + 2 * K * g + K * chi := by
      rw [abs_mul]
      exact add_le_add (add_le_add (by simpa only [abs_sub_comm] using hbin) hraw)
        (mul_le_mul hc₄ hmajor (abs_nonneg _) hK0)
    _ ≤ 8 * K ^ 2 * g := by
      have hKsq : K ≤ K ^ 2 := by nlinarith
      have hcg' := mul_le_mul_of_nonneg_left hcg hK0
      have hKg := mul_le_mul_of_nonneg_right hK hg.le
      have hKsqg := mul_le_mul_of_nonneg_right hKsq hg.le
      nlinarith

/-- A packet of length q can meet only O(K squared q/chi) fine major
intercept bins at a fixed original velocity bin. -/
theorem group_major_intercept_center {c : Fin 5 → ℝ} {b : Fin 6 → ℝ}
    {K q g chi t t₀ : ℝ} {tag gamma : Fin 2 → ℤ}
    (hK : 1 ≤ K) (hc : 0 < chi) (hcq : chi ≤ q) (hc1 : chi ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (htt₀ : |t - t₀| ≤ q)
    (hb₃ : |b 3| ≤ K) (hc₁ : |c 1| ≤ K)
    (hf : baseFit c K q g b t) (hb : group b chi g tag gamma) :
    |(tag 1 : ℝ) * chi -
      (c 0 + t₀ * (c 1 - (tag 0 : ℝ) * chi))| ≤ 8 * K ^ 2 * q := by
  have hK0 : 0 ≤ K := by linarith
  have hq : 0 < q := hc.trans_le hcq
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hmajor := group_major hc hb
  have hv : |(tag 0 : ℝ) * chi| ≤ 2 * K := by
    calc
      _ ≤ |b 3| + |b 3 - (tag 0 : ℝ) * chi| := by
        calc
          |(tag 0 : ℝ) * chi| = |b 3 - (b 3 - (tag 0 : ℝ) * chi)| := by ring_nf
          _ ≤ |b 3| + |b 3 - (tag 0 : ℝ) * chi| := abs_sub _ _
      _ ≤ K + chi := add_le_add hb₃ hmajor.2
      _ ≤ 2 * K := by linarith
  have hslope : |c 1 - (tag 0 : ℝ) * chi| ≤ 3 * K :=
    (abs_sub _ _).trans (by linarith)
  have hat : |(tag 1 : ℝ) * chi -
      (c 0 + t * (c 1 - (tag 0 : ℝ) * chi))| ≤ K * q + 2 * chi := by
    have heq : (tag 1 : ℝ) * chi - (c 0 + t * (c 1 - (tag 0 : ℝ) * chi)) =
        (b 0 + t * b 3 - c 0 - t * c 1) - (b 0 - (tag 1 : ℝ) * chi) -
          t * (b 3 - (tag 0 : ℝ) * chi) := by ring
    rw [heq]
    calc
      _ ≤ |b 0 + t * b 3 - c 0 - t * c 1| + |b 0 - (tag 1 : ℝ) * chi| +
          |t * (b 3 - (tag 0 : ℝ) * chi)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ K * q + chi + 1 * chi := by
        rw [abs_mul]
        exact add_le_add (add_le_add hf.1 hmajor.1)
          (mul_le_mul ht1 hmajor.2 (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  calc
    _ ≤ |(tag 1 : ℝ) * chi - (c 0 + t * (c 1 - (tag 0 : ℝ) * chi))| +
        |(c 0 + t * (c 1 - (tag 0 : ℝ) * chi)) -
          (c 0 + t₀ * (c 1 - (tag 0 : ℝ) * chi))| := abs_sub_le _ _ _
    _ ≤ (K * q + 2 * chi) + q * (3 * K) := by
      apply add_le_add hat
      rw [show (c 0 + t * (c 1 - (tag 0 : ℝ) * chi)) -
          (c 0 + t₀ * (c 1 - (tag 0 : ℝ) * chi)) =
          (t - t₀) * (c 1 - (tag 0 : ℝ) * chi) by ring, abs_mul]
      exact mul_le_mul htt₀ hslope (abs_nonneg _) hq.le
    _ ≤ 8 * K ^ 2 * q := by
      have hKsq : K ≤ K ^ 2 := by nlinarith
      have hKq := mul_le_mul_of_nonneg_right hK hq.le
      have hKsqg := mul_le_mul_of_nonneg_right hKsq hq.le
      nlinarith

/-- Center of the normalized Y strip contributed by one true entry. -/
def stripCenter (c : Fin 5 → ℝ) (chi g t₀ : ℝ) (tag gamma : Fin 2 → ℤ) : ℝ :=
  ((c 2 + c 4 * ((tag 1 : ℝ) * chi) - (gamma 0 : ℝ) * g) +
    t₀ * (c 3 + c 4 * ((tag 0 : ℝ) * chi) - (gamma 1 : ℝ) * g)) / g

/-- Each fixed packet/group contributes a scalar base rectangle of area
O(K squared q squared). This estimate retains all original occurrences. -/
theorem group_normalized_strip {c : Fin 5 → ℝ} {b : Fin 6 → ℝ}
    {K q g chi t t₀ : ℝ} {tag gamma : Fin 2 → ℤ}
    (hK : 1 ≤ K) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g)
    (hc : 0 < chi) (hcqg : chi ≤ q * g)
    (ht : t ∈ Icc (0 : ℝ) 1) (htt₀ : |t - t₀| ≤ q)
    (hc₄ : |c 4| ≤ K) (hf : baseFit c K q g b t)
    (hb : group b chi g tag gamma) :
    |(b 1 + t * b 4 - (gamma 0 : ℝ) * g - t * ((gamma 1 : ℝ) * g)) / g -
      stripCenter c chi g t₀ tag gamma| ≤ 16 * K ^ 2 * q := by
  have hK0 : 0 ≤ K := by linarith
  have hcg : chi ≤ g := hcqg.trans (by nlinarith)
  have hslope := group_slope_center hK hg hc hcg hc₄ hf hb
  have hmajor := group_major hc hb
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hbase : |(b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)) +
      c 4 * (b 0 - (tag 1 : ℝ) * chi) +
      t * c 4 * (b 3 - (tag 0 : ℝ) * chi)| ≤ 3 * K * q * g := by
    calc
      _ ≤ |b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)| +
          |c 4 * (b 0 - (tag 1 : ℝ) * chi)| +
          |t * c 4 * (b 3 - (tag 0 : ℝ) * chi)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K * q * g + K * chi + 1 * K * chi := by
        simp only [abs_mul]
        exact add_le_add (add_le_add hf.2.1
          (mul_le_mul hc₄ hmajor.1 (abs_nonneg _) hK0))
          (mul_le_mul (mul_le_mul ht1 hc₄ (abs_nonneg _) zero_le_one)
            hmajor.2 (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hcqg hK0]
  have hslope' : |c 3 + c 4 * ((tag 0 : ℝ) * chi) - (gamma 1 : ℝ) * g| ≤ 8 * K ^ 2 * g :=
    by simpa only [abs_sub_comm] using hslope
  have heq : (b 1 + t * b 4 - (gamma 0 : ℝ) * g - t * ((gamma 1 : ℝ) * g)) / g -
      stripCenter c chi g t₀ tag gamma =
      ((b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)) +
        c 4 * (b 0 - (tag 1 : ℝ) * chi) +
        t * c 4 * (b 3 - (tag 0 : ℝ) * chi) +
        (t - t₀) * (c 3 + c 4 * ((tag 0 : ℝ) * chi) - (gamma 1 : ℝ) * g)) / g := by
    unfold stripCenter
    ring
  rw [heq, abs_div, abs_of_pos hg]
  apply (div_le_iff₀ hg).mpr
  calc
    _ ≤ |(b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)) +
        c 4 * (b 0 - (tag 1 : ℝ) * chi) +
        t * c 4 * (b 3 - (tag 0 : ℝ) * chi)| +
        |(t - t₀) * (c 3 + c 4 * ((tag 0 : ℝ) * chi) - (gamma 1 : ℝ) * g)| := abs_add_le _ _
    _ ≤ 3 * K * q * g + q * (8 * K ^ 2 * g) := by
      rw [abs_mul]
      exact add_le_add hbase (mul_le_mul htt₀ hslope' (abs_nonneg _) hq.le)
    _ ≤ _ := by
      have hKsq : K ≤ K ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hKsq (mul_nonneg hq.le hg.le)
      nlinarith

end

end Submission.Obl.k4_general_parent_projected_layers
