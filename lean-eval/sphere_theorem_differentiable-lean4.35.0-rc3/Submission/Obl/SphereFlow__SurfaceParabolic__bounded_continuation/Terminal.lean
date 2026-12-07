import Mathlib

/-!
# Terminal limits from uniform time derivative bounds

These lemmas apply to the conformal factor and to chart derivatives once
parabolic estimates have supplied uniform time derivative bounds.
-/

open Set Filter Topology

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

/-- A family uniformly Lipschitz in time has a uniform terminal limit. If its
spatial slices are continuous, so is the limit. Compactness is not needed. -/
theorem exists_uniform_terminal_of_time_lipschitz
    {M F : Type*} [TopologicalSpace M] [MetricSpace F] [CompleteSpace F]
    {a T B : ℝ} (haT : a < T) {w : ℝ → M → F}
    (hc : ∀ t ∈ Ioo a T, Continuous (w t))
    (hb : ∀ s ∈ Ioo a T, ∀ t ∈ Ioo a T, ∀ x : M,
      dist (w s x) (w t x) ≤ B * dist s t) :
    ∃ phi : M → F, Continuous phi ∧ TendstoUniformly w phi (𝓝[<] T) ∧
      ∀ t ∈ Ioo a T, ∀ x : M, dist (w t x) (phi x) ≤ B * (T - t) := by
  have hmem : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT haT
  have hleft : Tendsto (fun p : ℝ × ℝ => p.1) ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 T) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst
  have hright : Tendsto (fun p : ℝ × ℝ => p.2) ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 T) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd
  have hzero : Tendsto (fun p : ℝ × ℝ => B * dist p.1 p.2)
      ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using tendsto_const_nhds.mul (hleft.dist hright)
  have hC : UniformCauchySeqOn w (𝓝[<] T) univ := by
    intro U hU
    obtain ⟨eps, heps, hsub⟩ := Metric.mem_uniformity_dist.mp hU
    filter_upwards [hmem.prod_mk hmem, hzero.eventually (gt_mem_nhds heps)] with p hp hpB
    intro x hx
    exact hsub ((hb p.1 hp.1 p.2 hp.2 x).trans_lt hpB)
  have hp : ∀ x : M, ∃ z : F, Tendsto (fun t => w t x) (𝓝[<] T) (𝓝 z) :=
    fun x => cauchy_map_iff_exists_tendsto.mp (hC.cauchy_map (mem_univ x))
  choose phi hphi using hp
  have hu : TendstoUniformly w phi (𝓝[<] T) :=
    tendstoUniformlyOn_univ.mp (hC.tendstoUniformlyOn_of_tendsto (fun x _ => hphi x))
  refine ⟨phi, hu.continuous (hmem.mono hc).frequently, hu, ?_⟩
  intro t ht x
  have hD : Tendsto (fun s => dist (w t x) (w s x)) (𝓝[<] T)
      (𝓝 (dist (w t x) (phi x))) := tendsto_const_nhds.dist (hphi x)
  have hL : Tendsto (fun s : ℝ => B * dist t s) (𝓝[<] T) (𝓝 (B * (T - t))) := by
    have : Tendsto (fun s : ℝ => B * dist t s) (𝓝[<] T) (𝓝 (B * dist t T)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.dist nhdsWithin_le_nhds)
    simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub] using this
  exact le_of_tendsto_of_tendsto hD hL (hmem.mono fun s hs => hb t ht s hs x)

/-- Uniform bounds on the temporal derivatives give a continuous uniform
terminal profile, together with a quantitative convergence bound. -/
theorem exists_uniform_terminal_of_time_derivative_bound
    {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a T B : ℝ} (haT : a < T) {w dw : ℝ → M → F}
    (hc : ∀ t ∈ Ioo a T, Continuous (w t))
    (hd : ∀ t ∈ Ioo a T, ∀ x : M, HasDerivAt (fun s => w s x) (dw t x) t)
    (hb : ∀ t ∈ Ioo a T, ∀ x : M, ‖dw t x‖ ≤ B) :
    ∃ phi : M → F, Continuous phi ∧ TendstoUniformly w phi (𝓝[<] T) ∧
      ∀ t ∈ Ioo a T, ∀ x : M, dist (w t x) (phi x) ≤ B * (T - t) := by
  apply exists_uniform_terminal_of_time_lipschitz haT hc
  intro s hs t ht x
  simpa only [dist_eq_norm] using
    (convex_Ioo a T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr x).hasDerivWithinAt) (fun r hr => hb r hr x) ht hs

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
