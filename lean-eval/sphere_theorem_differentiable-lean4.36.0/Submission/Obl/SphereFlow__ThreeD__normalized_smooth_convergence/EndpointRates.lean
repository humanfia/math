import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndpointAnalysis

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Set Filter
open scoped Topology

/-- Integrating a power derivative bound up to a known endpoint limit gives the
sharp power modulus, including its factor `1 / α`. -/
lemma norm_sub_limit_le_of_power_derivative_bound
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f f' : ℝ → B} {a T C α t : ℝ} {b : B}
    (hC : 0 ≤ C) (hα : 0 < α)
    (hf : ∀ u ∈ Ioo a T, HasDerivAt f (f' u) u)
    (hlim : Tendsto f (𝓝[<] T) (𝓝 b))
    (hbound : ∀ u ∈ Ioo a T, ‖f' u‖ ≤ C * (T - u) ^ (α - 1))
    (ht : t ∈ Ioo a T) :
    ‖f t - b‖ ≤ (C / α) * (T - t) ^ α := by
  apply le_of_tendsto (tendsto_const_nhds.sub hlim).norm
  filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
  have hu' : u ∈ Ioo a T := ⟨ht.1.trans hu.1, hu.2⟩
  have h := norm_sub_le_sub_of_derivative_bound hf
    (A := fun s => -(C / α) * (T - s) ^ α)
    (fun s hs => hasDerivAt_power_primitive hα hs.2) hbound ht hu' hu.1.le
  have hp : 0 ≤ (C / α) * (T - u) ^ α :=
    mul_nonneg (div_nonneg hC hα.le) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
  rw [norm_sub_rev] at h
  linarith

/-- A uniform positive-power derivative bound gives both uniform convergence and
a uniform quantitative convergence rate. -/
lemma exists_uniformLimit_with_power_rate
    {Z B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f f' : ℝ → Z → B) {a T C α : ℝ} {U : Set Z}
    (haT : a < T) (hC : 0 ≤ C) (hα : 0 < α)
    (hf : ∀ z ∈ U, ∀ u ∈ Ioo a T, HasDerivAt (fun t => f t z) (f' u z) u)
    (hbound : ∀ u ∈ Ioo a T, ∀ z ∈ U,
      ‖f' u z‖ ≤ C * (T - u) ^ (α - 1)) :
    ∃ F : Z → B, TendstoUniformlyOn f F (𝓝[<] T) U ∧
      ∀ t ∈ Ioo a T, ∀ z ∈ U, ‖f t z - F z‖ ≤ (C / α) * (T - t) ^ α := by
  obtain ⟨F, hF⟩ := exists_uniformLimit_of_power_derivative_bound f f' haT hα hf hbound
  refine ⟨F, hF, ?_⟩
  intro t ht z hz
  exact norm_sub_limit_le_of_power_derivative_bound hC hα (hf z hz)
    (hF.tendsto_at hz) (fun u hu => hbound u hu z hz) ht

/-- An approximate constant derivative and zero endpoint value identify the
linear extinction profile, with a quantitative error one power smaller. This
applies to the reciprocal scalar curvature once its evolution is controlled. -/
lemma linear_extinction_rate_of_derivative_error
    {f f' : ℝ → ℝ} {a T C α c t : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (hf : ∀ u ∈ Ioo a T, HasDerivAt f (f' u) u)
    (hlim : Tendsto f (𝓝[<] T) (𝓝 0))
    (hbound : ∀ u ∈ Ioo a T, |f' u + c| ≤ C * (T - u) ^ α)
    (ht : t ∈ Ioo a T) :
    |f t - c * (T - t)| ≤ C / (α + 1) * (T - t) ^ (α + 1) := by
  have hd : ∀ u ∈ Ioo a T,
      HasDerivAt (fun s => f s + c * s) (f' u + c) u := by
    intro u hu
    simpa using! (hf u hu).add ((hasDerivAt_id u).const_mul c)
  have hl : Tendsto (fun s => f s + c * s) (𝓝[<] T) (𝓝 (c * T)) := by
    simpa using hlim.add ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
      (show 𝓝[<] T ≤ 𝓝 T from nhdsWithin_le_nhds))
  have hb : ∀ u ∈ Ioo a T, ‖f' u + c‖ ≤ C * (T - u) ^ ((α + 1) - 1) := by
    simpa only [add_sub_cancel_right, Real.norm_eq_abs] using hbound
  have h := norm_sub_limit_le_of_power_derivative_bound hC (by linarith : 0 < α + 1)
    hd hl hb ht
  rw [Real.norm_eq_abs] at h
  convert h using 1
  congr 1
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
