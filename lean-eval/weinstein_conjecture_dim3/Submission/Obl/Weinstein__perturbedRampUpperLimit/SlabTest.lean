import Mathlib

/-! # Testing a uniformly convergent path on the unit interval -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.SlabTest

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Interval Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Uniform physical convergence on the ramp passes every continuous
time-dependent linear test under the time integral. -/
theorem integral {X : ℕ → ℝ → V} {Y T : ℝ → V}
    (hX : ∀ n, Continuous (X n)) (hY : Continuous Y) (hT : Continuous T)
    (h : TendstoUniformlyOn X Y atTop (Icc (0:ℝ) 1)) :
    Tendsto (fun n => ∫ t in (0:ℝ)..1, inner ℝ (X n t) (T t)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, inner ℝ (Y t) (T t))) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hT.continuousOn
  let L := max 1 B
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) (ε/(2*L)) (by positivity)] with n hn
  rw [Real.dist_eq,← Real.norm_eq_abs,← intervalIntegral.integral_sub
    (((hX n).inner hT).intervalIntegrable _ _) ((hY.inner hT).intervalIntegrable _ _)]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := ε/2)
    (f := fun t => inner ℝ (X n t) (T t)-inner ℝ (Y t) (T t)) (by
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)
      have hnt := hn t ht'
      rw [dist_comm,dist_eq_norm] at hnt
      rw [← inner_sub_left]
      apply (norm_inner_le_norm _ _).trans
      calc ‖X n t-Y t‖*‖T t‖ ≤ (ε/(2*L))*L :=
             mul_le_mul hnt.le ((hB t ht').trans (le_max_right ..)) (norm_nonneg _) (by positivity)
           _ = ε/2 := by field_simp)
  simpa only [sub_zero,abs_one,mul_one] using H.trans_lt (by simpa using half_lt_self hε)

/-- Integration by parts in physical time, including both boundary slices. -/
theorem parts {F F' T T' : ℝ → V}
    (df : ∀ t, HasDerivAt F (F' t) t) (dt : ∀ t, HasDerivAt T (T' t) t)
    (hF' : Continuous F') (hT' : Continuous T') :
    (∫ t in (0:ℝ)..1, inner ℝ (F' t) (T t)) =
      inner ℝ (F 1) (T 1) - inner ℝ (F 0) (T 0) - ∫ t in (0:ℝ)..1, inner ℝ (F t) (T' t) := by
  have hF := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have hT := continuous_iff_continuousAt.mpr fun t => (dt t).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => (df t).inner ℝ (dt t))
    (((hF.inner hT').add (hF'.inner hT)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (f := fun t => inner ℝ (F t) (T' t))
    (g := fun t => inner ℝ (F' t) (T t)) ((hF.inner hT').intervalIntegrable 0 1)
    ((hF'.inner hT).intervalIntegrable 0 1)] at h
  linarith only [h]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.SlabTest
