module

public import Poincare.Geometrization.Chapter04.FiniteRadialNumerics
public import Poincare.Geometrization.Chapter04.RadialContraction

@[expose] public section

/-!
# GC blueprint, Chapter 4: finite radial comparison

This file proves AC30 from the curvature-`-1` four-point inequality and
exact radial distance equalities on five points.  It uses no paths,
length-space hypothesis, local completeness, or local compactness.
The hyperbolic model scaling is the scalar calculation proved in AC03,
which is independent of that theorem's geometric hypotheses.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- The one-sided assertion in AC30: shortening one radial side through an
exact metric point can only increase the included comparison angle at the
radial vertex.  The exact split does not require a realizing path. -/
theorem hyperbolicComparisonAngle_le_of_exact_radial_split
    {X : Type*} [MetricSpace X] {Ω : Set X}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    {q u x z : X} (hq : q ∈ Ω) (hu : u ∈ Ω) (hx : x ∈ Ω) (hz : z ∈ Ω)
    (hqu : 0 < dist q u) (hux : 0 < dist u x)
    (hsplit : dist q x = dist q u + dist u x) (hqz : 0 < dist q z) :
    hyperbolicComparisonAngle q x z ≤ hyperbolicComparisonAngle q u z := by
  by_cases huz : u = z
  · subst z
    rw [hyperbolicComparisonAngle_swap q x u,
      hyperbolicComparisonAngle_eq_zero_of_dist_eq_add hqu hux hsplit]
    exact hyperbolicComparisonAngle_nonneg q u u
  have huzPos : 0 < dist u z := dist_pos.mpr huz
  have huq : 0 < dist u q := by simpa only [dist_comm] using hqu
  have hopposite : hyperbolicComparisonAngle u q x = Real.pi :=
    hyperbolicComparisonAngle_eq_pi_of_dist_eq_add hqu hux hsplit
  have hsumAngles :
      hyperbolicComparisonAngle u q z + hyperbolicComparisonAngle u x z ≤ Real.pi := by
    have h := hfour u hu q hq x hx z hz
    rw [hopposite, hyperbolicComparisonAngle_swap u z q] at h
    linarith
  have hcosSum := cos_add_nonneg_of_add_le_pi
    ⟨hyperbolicComparisonAngle_nonneg u q z, hyperbolicComparisonAngle_le_pi u q z⟩
    ⟨hyperbolicComparisonAngle_nonneg u x z, hyperbolicComparisonAngle_le_pi u x z⟩
    hsumAngles
  rw [cos_hyperbolicComparisonAngle huq huzPos,
    cos_hyperbolicComparisonAngle hux huzPos, dist_comm u q] at hcosSum
  have hcos := hyperbolicComparisonCosine_radial_le hqu hux huzPos hqz hcosSum
  rw [← hsplit] at hcos
  exact Real.arccos_le_arccos hcos

/-- Increasing the included comparison angle increases the same-fraction
hyperbolic model distance.  All radial data are ordinary metric distances;
no radial paths are part of the hypothesis. -/
theorem hyperbolicRadialModelDistance_le_of_comparisonAngle_le
    {X : Type*} [MetricSpace X] {q x y u v : X} {t : ℝ}
    (hqx : 0 < dist q x) (hqy : 0 < dist q y) (ht : 0 < t)
    (hqu : dist q u = t * dist q x) (hqv : dist q v = t * dist q y)
    (hangle : hyperbolicComparisonAngle q x y ≤ hyperbolicComparisonAngle q u v) :
    hyperbolicRadialModelDistance (dist q x) (dist q y) (dist x y) t t ≤
      dist u v := by
  have hquPos : 0 < dist q u := by rw [hqu]; positivity
  have hqvPos : 0 < dist q v := by rw [hqv]; positivity
  have hcos := cos_anti_of_mem_Icc
    ⟨hyperbolicComparisonAngle_nonneg q x y, hyperbolicComparisonAngle_le_pi q x y⟩
    ⟨hyperbolicComparisonAngle_nonneg q u v, hyperbolicComparisonAngle_le_pi q u v⟩
    hangle
  rw [cos_hyperbolicComparisonAngle hqx hqy,
    cos_hyperbolicComparisonAngle hquPos hqvPos, hqu, hqv] at hcos
  have hprod : 0 ≤ Real.sinh (t * dist q x) * Real.sinh (t * dist q y) := by
    exact mul_nonneg
      (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.le hqx.le))
      (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.le hqy.le))
  have hactual := hyperbolicEqualFractionArgument_one
    (c := dist u v) hquPos hqvPos
  unfold hyperbolicEqualFractionArgument at hactual
  simp only [one_mul, hqu, hqv] at hactual
  have harg : hyperbolicEqualFractionArgument
      (dist q x) (dist q y) (dist x y) t ≤ Real.cosh (dist u v) := by
    calc
      hyperbolicEqualFractionArgument (dist q x) (dist q y) (dist x y) t ≤
          Real.cosh (t * dist q x) * Real.cosh (t * dist q y) -
            Real.sinh (t * dist q x) * Real.sinh (t * dist q y) *
              hyperbolicComparisonCosine (t * dist q x) (t * dist q y) (dist u v) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hcos hprod) _
      _ = Real.cosh (dist u v) := hactual
  have hdiff : |dist q x - dist q y| ≤ dist x y := by
    simpa only [dist_comm x q, dist_comm y q] using abs_dist_sub_le x y q
  have hcosOne := hyperbolicComparisonCosine_le_one hqx hqy dist_nonneg hdiff
  have hgap : 0 ≤ 1 - hyperbolicComparisonCosine (dist q x) (dist q y) (dist x y) :=
    sub_nonneg.mpr hcosOne
  have hargOne : 1 ≤ hyperbolicEqualFractionArgument
      (dist q x) (dist q y) (dist x y) t := by
    have hnonneg : 0 ≤ hyperbolicEqualFractionArgument
        (dist q x) (dist q y) (dist x y) t - 1 := by
      rw [hyperbolicEqualFractionArgument_sub_one]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg hprod hgap)
    linarith
  have harcosh := (Real.arcosh_le_arcosh
    (zero_lt_one.trans_le hargOne) (Real.cosh_pos (dist u v))).mpr harg
  rw [Real.arcosh_cosh dist_nonneg] at harcosh
  rw [hyperbolicRadialModelDistance,
    ite_eq_right hqx.ne', ite_eq_right hqy.ne']
  exact harcosh

/-- The printed radial coefficient is strictly positive. -/
theorem finite_radial_factor_pos {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    0 < t * D / Real.sinh D :=
  div_pos (mul_pos ht hD) (Real.sinh_pos_iff.mpr hD)

/-- **AC30, finite radial comparison in a common comparison region.**

Only the five listed points and the two exact radial splits enter this
proof.  Coincident outer endpoints or coincident intermediate points are
allowed. -/
theorem finite_radial_comparison_on
    {X : Type*} [MetricSpace X] {Ω : Set X}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    {q x y u v : X}
    (hq : q ∈ Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) (hu : u ∈ Ω) (hv : v ∈ Ω)
    {D t : ℝ}
    (hqx : 0 < dist q x) (hqxD : dist q x ≤ D)
    (hqy : 0 < dist q y) (hqyD : dist q y ≤ D)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hqu : dist q u = t * dist q x) (hux : dist u x = (1 - t) * dist q x)
    (hqv : dist q v = t * dist q y) (hvy : dist v y = (1 - t) * dist q y) :
    (t * D / Real.sinh D) * dist x y ≤ dist u v := by
  have hquPos : 0 < dist q u := by rw [hqu]; exact mul_pos ht0 hqx
  have hqvPos : 0 < dist q v := by rw [hqv]; exact mul_pos ht0 hqy
  have huxPos : 0 < dist u x := by
    rw [hux]
    exact mul_pos (sub_pos.mpr ht1) hqx
  have hvyPos : 0 < dist v y := by
    rw [hvy]
    exact mul_pos (sub_pos.mpr ht1) hqy
  have hsplitX : dist q x = dist q u + dist u x := by rw [hqu, hux]; ring
  have hsplitY : dist q y = dist q v + dist v y := by rw [hqv, hvy]; ring
  have hfirst := hyperbolicComparisonAngle_le_of_exact_radial_split
    hfour hq hu hx hy hquPos huxPos hsplitX hqy
  have hsecond := hyperbolicComparisonAngle_le_of_exact_radial_split
    hfour hq hv hy hu hqvPos hvyPos hsplitY hquPos
  rw [hyperbolicComparisonAngle_swap q y u,
    hyperbolicComparisonAngle_swap q v u] at hsecond
  have hdiff : |dist q x - dist q y| ≤ dist x y := by
    simpa only [dist_comm x q, dist_comm y q] using abs_dist_sub_le x y q
  have hmodel := hyperbolicRadialModelDistance_same_fraction_lower_of_pos
    (hqx.trans_le hqxD) hqx hqy dist_nonneg hqxD hqyD hdiff ht0.le ht1.le
  exact hmodel.trans (hyperbolicRadialModelDistance_le_of_comparisonAngle_le
    hqx hqy ht0 hqu hqv (hfirst.trans hsecond))

/-- **AC30, finite radial comparison on exactly five points.**

This specialization makes explicit that comparison is required only on the
finite configuration, with no surrounding metric-region hypotheses. -/
theorem finite_radial_comparison
    {X : Type*} [MetricSpace X] {q x y u v : X}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn ({q, x, y, u, v} : Set X))
    {D t : ℝ}
    (hqx : 0 < dist q x) (hqxD : dist q x ≤ D)
    (hqy : 0 < dist q y) (hqyD : dist q y ≤ D)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hqu : dist q u = t * dist q x) (hux : dist u x = (1 - t) * dist q x)
    (hqv : dist q v = t * dist q y) (hvy : dist v y = (1 - t) * dist q y) :
    (t * D / Real.sinh D) * dist x y ≤ dist u v := by
  exact finite_radial_comparison_on hfour
    (by simp) (by simp) (by simp) (by simp) (by simp)
    hqx hqxD hqy hqyD ht0 ht1 hqu hux hqv hvy

end

end Poincare.Geometrization.Chapter04
