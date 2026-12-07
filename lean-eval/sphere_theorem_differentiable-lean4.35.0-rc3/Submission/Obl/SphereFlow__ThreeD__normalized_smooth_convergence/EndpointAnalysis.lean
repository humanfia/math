import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Set Filter
open scoped Topology

section UniformLimits

variable {Z B : Type*} [NormedAddCommGroup B]

/-- A common scalar modulus of variation with a finite limit makes an arbitrary
family uniformly Cauchy. The parameter and the set of evaluation points need not
be compact. -/
lemma uniformCauchy_of_variation_bound {J : Type*} {l : Filter J}
    (f : J → Z → B) (A : J → ℝ) {L : ℝ} {s : Set J} {U : Set Z}
    (hs : s ∈ l) (hA : Tendsto A l (𝓝 L))
    (hvar : ∀ t ∈ s, ∀ u ∈ s, ∀ z ∈ U,
      ‖f t z - f u z‖ ≤ |A t - A u|) :
    UniformCauchySeqOn f l U := by
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  have hsmall : ∀ᶠ t in l, dist (A t) L < ε / 2 :=
    (Metric.tendsto_nhds.mp hA) (ε / 2) (half_pos hε)
  filter_upwards [(hsmall.and hs).prod_mk (hsmall.and hs)] with p hp
  intro z hz
  apply hεV
  calc
    dist (f p.1 z) (f p.2 z) ≤ dist (A p.1) (A p.2) := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hvar p.1 hp.1.2 p.2 hp.2.2 z hz
    _ ≤ dist (A p.1) L + dist (A p.2) L := dist_triangle_right _ _ _
    _ < ε := by linarith [hp.1.1, hp.2.1]

/-- Completeness upgrades the preceding variation estimate to uniform convergence. -/
lemma exists_uniformLimit_of_variation_bound [CompleteSpace B] {J : Type*} {l : Filter J} [l.NeBot]
    (f : J → Z → B) (A : J → ℝ) {L : ℝ} {s : Set J} {U : Set Z}
    (hs : s ∈ l) (hA : Tendsto A l (𝓝 L))
    (hvar : ∀ t ∈ s, ∀ u ∈ s, ∀ z ∈ U,
      ‖f t z - f u z‖ ≤ |A t - A u|) :
    ∃ F : Z → B, TendstoUniformlyOn f F l U := by
  classical
  have hc := uniformCauchy_of_variation_bound f A hs hA hvar
  refine ⟨fun z => l.limUnder (fun t => f t z), hc.tendstoUniformlyOn_of_tendsto ?_⟩
  intro z hz
  obtain ⟨b, hb⟩ := cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map hz)
  simpa only [hb.limUnder_eq] using hb

end UniformLimits

section DerivativeBounds

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The mean-value comparison theorem integrates a time derivative bounded by the
derivative of a scalar function. This version only requires derivatives on the
open interval where the flow is defined. -/
lemma norm_sub_le_sub_of_derivative_bound
    {f f' : ℝ → B} {A A' : ℝ → ℝ} {a T s t : ℝ}
    (hf : ∀ u ∈ Ioo a T, HasDerivAt f (f' u) u)
    (hA : ∀ u ∈ Ioo a T, HasDerivAt A (A' u) u)
    (hbound : ∀ u ∈ Ioo a T, ‖f' u‖ ≤ A' u)
    (hs : s ∈ Ioo a T) (ht : t ∈ Ioo a T) (hst : s ≤ t) :
    ‖f t - f s‖ ≤ A t - A s := by
  have hsub : Icc s t ⊆ Ioo a T := fun u hu =>
    ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  have hf0 : ContinuousOn (fun u => f u - f s) (Icc s t) :=
    fun u hu => ((hf u (hsub hu)).sub_const (f s)).continuousAt.continuousWithinAt
  have hf1 : ∀ u ∈ Ico s t,
      HasDerivWithinAt (fun u => f u - f s) (f' u) (Ici u) u :=
    fun u hu => ((hf u (hsub (Ico_subset_Icc_self hu))).sub_const (f s)).hasDerivWithinAt
  have hA0 : ContinuousOn (fun u => A u - A s) (Icc s t) :=
    fun u hu => ((hA u (hsub hu)).sub_const (A s)).continuousAt.continuousWithinAt
  have hA1 : ∀ u ∈ Ico s t,
      HasDerivWithinAt (fun u => A u - A s) (A' u) (Ici u) u :=
    fun u hu => ((hA u (hsub (Ico_subset_Icc_self hu))).sub_const (A s)).hasDerivWithinAt
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' hf0 hf1
    (by simp) hA0 hA1
    (fun u hu => hbound u (hsub (Ico_subset_Icc_self hu))) ⟨hst, le_rfl⟩

/-- A derivative bound by a scalar derivative is a symmetric variation bound. -/
lemma norm_sub_le_abs_sub_of_derivative_bound
    {f f' : ℝ → B} {A A' : ℝ → ℝ} {a T s t : ℝ}
    (hf : ∀ u ∈ Ioo a T, HasDerivAt f (f' u) u)
    (hA : ∀ u ∈ Ioo a T, HasDerivAt A (A' u) u)
    (hbound : ∀ u ∈ Ioo a T, ‖f' u‖ ≤ A' u)
    (hs : s ∈ Ioo a T) (ht : t ∈ Ioo a T) :
    ‖f t - f s‖ ≤ |A t - A s| := by
  rcases le_total s t with hst | hts
  · exact (norm_sub_le_sub_of_derivative_bound hf hA hbound hs ht hst).trans (le_abs_self _)
  · rw [norm_sub_rev, abs_sub_comm]
    exact (norm_sub_le_sub_of_derivative_bound hf hA hbound ht hs hts).trans (le_abs_self _)

/-- A common primitive with finite limit gives uniform endpoint convergence of a
family whose time derivatives it controls. Apply this to each chart derivative. -/
lemma exists_uniformLimit_of_derivative_bound [CompleteSpace B]
    {Z : Type*} (f f' : ℝ → Z → B) {A A' : ℝ → ℝ} {a T L : ℝ} {U : Set Z}
    (haT : a < T)
    (hf : ∀ z ∈ U, ∀ u ∈ Ioo a T, HasDerivAt (fun t => f t z) (f' u z) u)
    (hA : ∀ u ∈ Ioo a T, HasDerivAt A (A' u) u)
    (hlim : Tendsto A (𝓝[<] T) (𝓝 L))
    (hbound : ∀ u ∈ Ioo a T, ∀ z ∈ U, ‖f' u z‖ ≤ A' u) :
    ∃ F : Z → B, TendstoUniformlyOn f F (𝓝[<] T) U := by
  apply exists_uniformLimit_of_variation_bound f A (Ioo_mem_nhdsLT haT) hlim
  intro t ht u hu z hz
  exact norm_sub_le_abs_sub_of_derivative_bound (hf z hz) hA
    (fun u hu => hbound u hu z hz) hu ht

/-- The primitive of a positive-power decay rate has a finite limit at the
singular time. This is the original-time form of exponential decay in normalized
time. -/
lemma hasDerivAt_power_primitive {T C α t : ℝ} (hα : 0 < α) (ht : t < T) :
    HasDerivAt (fun u : ℝ => -(C / α) * (T - u) ^ α)
      (C * (T - t) ^ (α - 1)) t := by
  have hd := (((hasDerivAt_id t).const_sub T).rpow_const (p := α)
    (Or.inl (sub_pos.mpr ht).ne')).const_mul (-(C / α))
  convert hd using 1 <;> dsimp
  field_simp [hα.ne']

/-- A power bound with exponent strictly greater than `-1` is integrable and
therefore suffices for uniform endpoint convergence, with no assumption on the
size or compactness of the set `U`. -/
lemma exists_uniformLimit_of_power_derivative_bound [CompleteSpace B]
    {Z : Type*} (f f' : ℝ → Z → B) {a T C α : ℝ} {U : Set Z}
    (haT : a < T) (hα : 0 < α)
    (hf : ∀ z ∈ U, ∀ u ∈ Ioo a T, HasDerivAt (fun t => f t z) (f' u z) u)
    (hbound : ∀ u ∈ Ioo a T, ∀ z ∈ U,
      ‖f' u z‖ ≤ C * (T - u) ^ (α - 1)) :
    ∃ F : Z → B, TendstoUniformlyOn f F (𝓝[<] T) U := by
  apply exists_uniformLimit_of_derivative_bound f f' haT hf
    (A := fun u => -(C / α) * (T - u) ^ α) (L := 0)
    (fun u hu => hasDerivAt_power_primitive hα hu.2) ?_ hbound
  have hcont : ContinuousAt (fun u : ℝ => -(C / α) * (T - u) ^ α) T := by
    fun_prop (disch := positivity)
  simpa [Real.zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end DerivativeBounds

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
