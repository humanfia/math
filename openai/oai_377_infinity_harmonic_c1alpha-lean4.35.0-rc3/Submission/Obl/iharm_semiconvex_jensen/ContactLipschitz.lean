import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_semiconvex_jensen
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma lower_support_of_upper {h : E → ℝ} {x₀ z p : E} {r C : ℝ}
    (hc : ConvexOn ℝ (Metric.ball x₀ r) h) (hz : z ∈ Metric.ball x₀ r)
    (hu : ∀ x ∈ Metric.ball x₀ r,
      h x ≤ h z + inner ℝ p (x-z) + C/2*‖x-z‖^2) :
    ∀ x ∈ Metric.ball x₀ r, h z + inner ℝ p (x-z) ≤ h x := by
  intro x hx
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), z + t • (z-x) ∈ Metric.ball x₀ r := by
    have hcont : Continuous (fun t : ℝ => z + t • (z-x)) := by fun_prop
    have htend : Tendsto (fun t : ℝ => z + t • (z-x)) (𝓝 (0:ℝ)) (𝓝 z) := by
      simpa using hcont.tendsto (0:ℝ)
    exact htend.eventually_mem (Metric.isOpen_ball.mem_nhds hz)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      h z + inner ℝ p (x-z) ≤ h x + C/2*t*‖x-z‖^2 := by
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht ht01
    have hden : 0 < 1+t := by linarith [ht01.1]
    have hsum : 1/(1+t) + t/(1+t) = 1 := by field_simp
    have heq : (1/(1+t)) • (z + t • (z-x)) + (t/(1+t)) • x = z := by
      rw [smul_add, smul_smul, smul_sub]
      have hm : (1/(1+t)) * t = t/(1+t) := by ring
      rw [hm]
      calc
        (1/(1+t)) • z + ((t/(1+t)) • z - (t/(1+t)) • x) +
            (t/(1+t)) • x = (1/(1+t) + t/(1+t)) • z := by module
        _ = z := by rw [hsum, one_smul]
    have hcv := hc.2 ht hx (by positivity : (0:ℝ) ≤ 1/(1+t))
      (div_nonneg ht01.1.le hden.le) hsum
    rw [heq] at hcv
    have hup := hu _ ht
    have hn : ‖(z+t • (z-x))-z‖^2 = t^2*‖x-z‖^2 := by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [norm_sub_rev z x]
    have hi : inner ℝ p ((z+t • (z-x))-z) = -t*inner ℝ p (x-z) := by
      simp only [add_sub_cancel_left, real_inner_smul_right]
      rw [← neg_sub x z, inner_neg_right]
      ring
    rw [hn, hi] at hup
    simp only [smul_eq_mul] at hcv
    have hcv' := (mul_le_mul_iff_of_pos_left hden).mpr hcv
    have hcv'' : (1+t)*h z ≤ h (z+t • (z-x)) + t*h x := by
      field_simp at hcv'
      nlinarith [hcv']
    have hmul : t*(h z + inner ℝ p (x-z)) ≤
        t*(h x+C/2*t*‖x-z‖^2) := by nlinarith
    exact (mul_le_mul_iff_of_pos_left ht01.1).mp hmul
  have htend : Tendsto (fun t : ℝ => h x + C/2*t*‖x-z‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (h x)) := by
    have hcon : Continuous (fun t : ℝ => h x+C/2*t*‖x-z‖^2) := by fun_prop
    simpa using (hcon.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend hh

lemma convex_contact_lipschitz {h : E → ℝ} {x₀ y z p q : E} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hc : ConvexOn ℝ (Metric.ball x₀ r) h)
    (hy : ‖y-x₀‖ < r/4) (hz : ‖z-x₀‖ < r/4)
    (hyp : ∀ x ∈ Metric.ball x₀ r,
      h x ≤ h y + inner ℝ p (x-y) + C/2*‖x-y‖^2)
    (hzq : ∀ x ∈ Metric.ball x₀ r,
      h x ≤ h z + inner ℝ q (x-z) + C/2*‖x-z‖^2) :
    ‖p-q‖ ≤ C*‖y-z‖ := by
  have hyb : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hzb : z ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hlow := lower_support_of_upper hc hyb hyp
  have hd : ‖y-z‖ < r/2 := by
    calc
      ‖y-z‖ ≤ ‖y-x₀‖ + ‖z-x₀‖ := by
        simpa only [norm_sub_rev x₀ z] using norm_sub_le_norm_sub_add_norm_sub y x₀ z
      _ < r/2 := by linarith
  by_cases hpq : p-q = 0
  · rw [hpq, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  have hv : 0 < ‖p-q‖ := norm_pos_iff.mpr hpq
  let e : E := ‖p-q‖⁻¹ • (p-q)
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hv.ne'
  have hie : inner ℝ (p-q) e = ‖p-q‖ := by
    simp only [e, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have htbound : ∀ t ∈ Ioo ‖y-z‖ (r/2), ‖p-q‖ ≤ C*t := by
    intro t ht
    have htpos : 0 < t := lt_of_le_of_lt (norm_nonneg _) ht.1
    let w : E := z+t • e
    have hwb : w ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖w-x₀‖ = ‖(z-x₀)+t • e‖ := by congr 1; dsimp [w]; abel
        _ ≤ ‖z-x₀‖+‖t • e‖ := norm_add_le _ _
        _ = ‖z-x₀‖+t := by rw [norm_smul_of_nonneg htpos.le, he, mul_one]
        _ < r := by linarith [ht.2]
    have h1 := hlow w hwb
    have h2 := hzq w hwb
    have h3 := hyp z hzb
    have hwn : ‖w-z‖^2 = t^2 := by
      simp only [w, add_sub_cancel_left, norm_smul_of_nonneg htpos.le, he, mul_one]
    have hwy : inner ℝ p (w-y) = inner ℝ p (z-y) + t*inner ℝ p e := by
      rw [show w-y = (z-y)+t • e by dsimp [w]; abel, inner_add_right,
        real_inner_smul_right]
    have hwz : inner ℝ q (w-z) = t*inner ℝ q e := by
      simp only [w, add_sub_cancel_left, real_inner_smul_right]
    have hnorm : ‖z-y‖^2 = ‖y-z‖^2 := by rw [norm_sub_rev]
    rw [hwy] at h1
    rw [hwz, hwn] at h2
    rw [hnorm] at h3
    have hin : inner ℝ p e - inner ℝ q e = ‖p-q‖ := by
      rw [← inner_sub_left]
      exact hie
    have hbase : t*‖p-q‖ ≤ C/2*(‖y-z‖^2+t^2) := by nlinarith
    have hsq : ‖y-z‖^2 ≤ t^2 := by nlinarith [norm_nonneg (y-z), ht.1]
    have hCsq := mul_le_mul_of_nonneg_left hsq hC
    have hmul : t*‖p-q‖ ≤ t*(C*t) := by nlinarith
    exact (mul_le_mul_iff_of_pos_left htpos).mp hmul
  have hdcl : ‖y-z‖ ∈ closure (Ioo ‖y-z‖ (r/2)) := by
    rw [closure_Ioo hd.ne]
    exact ⟨le_rfl, hd.le⟩
  exact ContinuousWithinAt.closure_le hdcl continuousWithinAt_const
    (by fun_prop : ContinuousWithinAt (fun t : ℝ => C*t) (Ioo ‖y-z‖ (r/2)) ‖y-z‖)
    htbound

/-- Covectors of fixed-curvature upper paraboloids for a semiconvex function
vary Lipschitz continuously on the inner quarter ball. -/
theorem contact_covector_lipschitz
    {f : E → ℝ} {x₀ : E} {r η K : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hconv : ConvexOn ℝ (Metric.ball x₀ r) (fun x => f x + K / 2 * ‖x‖ ^ 2))
    {y z p q : E} (hy : ‖y - x₀‖ < r / 4) (hz : ‖z - x₀‖ < r / 4)
    (hyp : ∀ x ∈ Metric.ball x₀ r, f x ≤ f y + inner ℝ p (x - y) + η / 2 * ‖x - y‖ ^ 2)
    (hzq : ∀ x ∈ Metric.ball x₀ r, f x ≤ f z + inner ℝ q (x - z) + η / 2 * ‖x - z‖ ^ 2) :
    ‖p - q‖ ≤ (2 * K + η) * ‖y - z‖ := by
  have hupper {u v : E}
      (hu : ∀ x ∈ Metric.ball x₀ r,
        f x ≤ f u + inner ℝ v (x-u) + η/2*‖x-u‖^2) :
      ∀ x ∈ Metric.ball x₀ r,
        f x+K/2*‖x‖^2 ≤ f u+K/2*‖u‖^2 + inner ℝ (v+K • u) (x-u) +
          (K+η)/2*‖x-u‖^2 := by
    intro x hx
    have hn : ‖x‖^2 = ‖u‖^2 + 2*inner ℝ u (x-u) + ‖x-u‖^2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (x-u)
    have hh := hu x hx
    simp only [inner_add_left, real_inner_smul_left]
    rw [hn]
    nlinarith
  have hcontact := convex_contact_lipschitz hr (add_nonneg hK hη) hconv hy hz
    (hupper hyp) (hupper hzq)
  have heq : p-q = ((p+K • y)-(q+K • z))-K • (y-z) := by
    simp only [smul_sub]
    abel
  calc
    ‖p-q‖ = ‖((p+K • y)-(q+K • z))-K • (y-z)‖ := congrArg norm heq
    _ ≤ ‖(p+K • y)-(q+K • z)‖ + ‖K • (y-z)‖ := norm_sub_le _ _
    _ ≤ (K+η)*‖y-z‖ + K*‖y-z‖ := by
      rw [norm_smul_of_nonneg hK]
      exact add_le_add hcontact le_rfl
    _ = (2*K+η)*‖y-z‖ := by ring

end Submission.Obl.iharm_semiconvex_jensen
