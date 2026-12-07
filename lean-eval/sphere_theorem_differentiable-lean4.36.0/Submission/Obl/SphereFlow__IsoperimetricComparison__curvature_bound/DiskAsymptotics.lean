import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.Asymptotics

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

/-- The Rosenau comparison extracts curvature along any shrinking family of
disks. There is no need to invert the area parameter. -/
theorem curvature_le_of_disk_comparison {α : Type*} {l : Filter α} [l.NeBot]
    {A L : α → ℝ} {k z K : ℝ} (hk : 0 < k) (hz : 0 < z)
    (hA : Tendsto A l (𝓝 0)) (hApos : ∀ᶠ r in l, 0 < A r)
    (hK : Tendsto (fun r => (4 * Real.pi * A r - L r ^ 2) / A r ^ 2) l (𝓝 K))
    (hcomp : ∀ᶠ r in l,
      16 * Real.pi ^ 2 / k * rosenauProfile z (k * A r / (4 * Real.pi)) ≤ L r ^ 2) :
    K ≤ k * (z * Real.cosh z / Real.sinh z) := by
  have harea : Tendsto (fun r => k * A r / (4 * Real.pi)) l (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.mul hA).div_const (4 * Real.pi)
    · filter_upwards [hApos] with r hr
      exact Set.mem_Ioi.mpr (div_pos (mul_pos hk hr) (by positivity))
  have hR := (rosenauProfile_curvature_limit hz).comp harea
  have hR' := hR.const_mul k
  apply le_of_tendsto_of_tendsto hK hR'
  filter_upwards [hApos, hcomp] with r hr hc
  have heq :
      k * ((k * A r / (4 * Real.pi) - rosenauProfile z (k * A r / (4 * Real.pi))) /
        (k * A r / (4 * Real.pi)) ^ 2) =
      (4 * Real.pi * A r -
        16 * Real.pi ^ 2 / k * rosenauProfile z (k * A r / (4 * Real.pi))) / A r ^ 2 := by
    field_simp
    ring
  dsimp only [Function.comp_def]
  rw [heq]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hc _) (sq_nonneg _)

/-- A local second-order Taylor remainder divided by the square of the
parameter tends to zero. -/
theorem second_order_taylor_limit {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun r => (f r - (f 0 + deriv f 0 * r + deriv (deriv f) 0 / 2 * r ^ 2)) /
      r ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let S := Metric.ball (0 : ℝ) ε
  have hS : S ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  have hc : ContDiffOn ℝ 2 f S := hfs.mono hball
  have ht := Real.taylor_tendsto (convex_ball (0 : ℝ) ε)
    (Metric.mem_ball_self hε) hc
  change Tendsto (fun r => (f r - taylorWithinEval f 2 S 0 r) / (r - 0) ^ 2)
    (𝓝[S] (0 : ℝ)) (𝓝 0) at ht
  have hi (n : ℕ) : iteratedDerivWithin n f S 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε)
  have heval : ∀ r, taylorWithinEval f 2 S 0 r =
      f 0 + deriv f 0 * r + deriv (deriv f) 0 / 2 * r ^ 2 := by
    intro r
    norm_num [taylorWithinEval_succ, hi, iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  simpa only [nhdsWithin_eq_nhds.mpr hS, sub_zero, heval] using ht

theorem second_order_quotient_limit {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hd : deriv f 0 = 0) :
    Tendsto (fun r => (f r - f 0) / r ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (deriv f) 0 / 2)) := by
  have ht := (second_order_taylor_limit hf).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hh := ht.add_const (deriv (deriv f) 0 / 2)
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  rw [hd]
  field_simp
  ring

/-- The curvature deficit from the two reduced Taylor expansions. The area
and perimeter are `r² * a r` and `r * b r`, respectively. -/
theorem disk_deficit_limit {a b : ℝ → ℝ} {a₂ b₂ : ℝ}
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 Real.pi))
    (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)))
    (ha₂ : Tendsto (fun r => (a r - Real.pi) / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 a₂))
    (hb₂ : Tendsto (fun r => (b r - 2 * Real.pi) / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 b₂)) :
    Tendsto (fun r => (4 * Real.pi * (r ^ 2 * a r) - (r * b r) ^ 2) /
      (r ^ 2 * a r) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (4 * (a₂ - b₂) / Real.pi)) := by
  have hn := (ha₂.const_mul (4 * Real.pi)).sub (hb₂.mul (hb.add_const (2 * Real.pi)))
  have hh := hn.div (ha.pow 2) (by positivity : Real.pi ^ 2 ≠ 0)
  have hvalue : (4 * Real.pi * a₂ - b₂ * (2 * Real.pi + 2 * Real.pi)) / Real.pi ^ 2 =
      4 * (a₂ - b₂) / Real.pi := by field_simp; ring
  rw [hvalue] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,
    ha.eventually (eventually_gt_nhds Real.pi_pos)] with r hr hra
  have hr0 : r ≠ 0 := ne_of_gt hr
  have ha0 : a r ≠ 0 := ne_of_gt hra
  simp only [Pi.div_apply]
  field_simp
  ring

theorem disk_deficit_limit_of_smooth {a b : ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0)
    (ha₀ : a 0 = Real.pi) (hb₀ : b 0 = 2 * Real.pi)
    (ha₁ : deriv a 0 = 0) (hb₁ : deriv b 0 = 0) :
    Tendsto (fun r => (4 * Real.pi * (r ^ 2 * a r) - (r * b r) ^ 2) /
      (r ^ 2 * a r) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * (deriv (deriv a) 0 - deriv (deriv b) 0) / Real.pi)) := by
  have hca : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    simpa only [ha₀] using ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
    simpa only [hb₀] using hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hqa := second_order_quotient_limit ha ha₁
  have hqb := second_order_quotient_limit hb hb₁
  rw [ha₀] at hqa
  rw [hb₀] at hqb
  convert disk_deficit_limit hca hcb hqa hqb using 1
  congr 1
  ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
