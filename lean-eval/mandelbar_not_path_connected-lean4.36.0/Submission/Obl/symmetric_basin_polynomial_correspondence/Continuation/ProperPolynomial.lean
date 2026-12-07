import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.FiniteValence
import Submission.Obl.backward_invariant_entire_correspondence_algebraic

open Set Filter Topology Function

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A proper entire function is polynomial. The reciprocal at infinity
extends with a zero of finite order, which gives polynomial growth. -/
theorem entire_isProper_exists_polynomial {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hp : IsProperMap f) :
    ∃ H : Polynomial ℂ, ∀ w : ℂ, f w = H.eval w := by
  classical
  have ht : Tendsto f (cocompact ℂ) (cocompact ℂ) :=
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  have hi0 : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  have hiInf : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hfn : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f w⁻¹ ≠ 0 := by
    filter_upwards [(tendsto_norm_cocompact_atTop.comp (ht.comp hi0)).eventually
      (eventually_gt_atTop 0)] with w hw
    exact norm_pos_iff.mp hw
  have hlim : Tendsto (fun w : ℂ => (f w⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    exact hi.comp (ht.comp hi0)
  let g : ℂ → ℂ := Function.update (fun w => (f w⁻¹)⁻¹) 0 0
  have hgc : ContinuousAt g 0 := continuousAt_update_same.mpr hlim
  have hgd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g w := by
    filter_upwards [hfn, self_mem_nhdsWithin] with w hw hw0
    have he : g =ᶠ[𝓝 w] (fun z => (f z⁻¹)⁻¹) := by
      filter_upwards [eventually_ne_nhds hw0] with z hz
      simp only [g, Function.update_of_ne hz]
    exact he.differentiableAt_iff.mpr
      (((hf _).comp w (differentiableAt_inv hw0)).inv hw)
  have hga := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgd hgc
  have hgnot : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), g w = 0 := by
    intro hz
    have hempty : ∀ᶠ w in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [hz.filter_mono nhdsWithin_le_nhds, hfn, self_mem_nhdsWithin]
        with w hw hn hw0
      exact inv_ne_zero hn (by simpa only [g, Function.update_of_ne hw0] using hw)
    exact hempty.exists.elim (fun _ h => h)
  obtain ⟨n, u, hua, hu0, he⟩ := hga.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hgnot
  let δ : ℝ := ‖u 0‖ / 2
  have hδ : 0 < δ := by exact div_pos (norm_pos_iff.mpr hu0) (by norm_num)
  have huLower : ∀ᶠ w in 𝓝 (0 : ℂ), δ ≤ ‖u w‖ :=
    (hua.continuousAt.norm.tendsto.eventually
      (lt_mem_nhds (show δ < ‖u 0‖ by dsimp [δ]; linarith [norm_pos_iff.mpr hu0]))).mono
        (fun _ hw => hw.le)
  have hgrowth : ∀ᶠ w in cocompact ℂ, ‖f w‖ ≤ δ⁻¹ * ‖w‖ ^ n := by
    have hit := hiInf.mono_right nhdsWithin_le_nhds
    filter_upwards [hit.eventually he, hit.eventually huLower,
      hiInf.eventually self_mem_nhdsWithin] with w hw hu hw0
    simp only [g, Function.update_of_ne hw0, inv_inv, sub_zero, smul_eq_mul] at hw
    have hexpr : f w = (u w⁻¹)⁻¹ * w ^ n := by
      simpa only [inv_inv, mul_inv_rev, inv_pow] using congrArg (fun z : ℂ => z⁻¹) hw
    rw [hexpr, norm_mul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hu) (by positivity)
  rw [← Metric.cobounded_eq_cocompact] at hgrowth
  obtain ⟨R, _, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hgrowth
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuous.continuousOn
  let M : ℝ := max 0 (max C δ⁻¹)
  have hM : 0 ≤ M := le_max_left _ _
  apply Submission.Obl.backward_invariant_entire_correspondence_algebraic.exists_polynomial_of_growth hf
    (A := M) (D := n)
  intro w
  by_cases hw : ‖w‖ ≤ R
  · calc ‖f w‖ ≤ C := hC w (mem_closedBall_zero_iff.mpr hw)
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ M * (1 + ‖w‖) ^ n := le_mul_of_one_le_right hM (one_le_pow₀ (by linarith [norm_nonneg w]))
  · calc ‖f w‖ ≤ δ⁻¹ * ‖w‖ ^ n := hR (by simpa using hw)
      _ ≤ M * (1 + ‖w‖) ^ n := by
        apply mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
          (pow_le_pow_left₀ (norm_nonneg w) (by linarith : ‖w‖ ≤ 1 + ‖w‖) n) (by positivity) hM

/-- A nonconstant entire function of uniformly finite valence is a polynomial. -/
theorem entire_finite_valence_exists_polynomial {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ w, f w ≠ f 0) {N : ℕ}
    (hN : ∀ (s : Finset ℂ) (y : ℂ), (∀ x ∈ s, f x = y) → s.card ≤ N) :
    ∃ H : Polynomial ℂ, ∀ w : ℂ, f w = H.eval w :=
  entire_isProper_exists_polynomial hf (entire_finite_valence_isProper hf hne hN)

/-- Polynomial growth only needs to be checked outside a compact set. -/
theorem entire_polynomial_of_eventual_growth {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {A : ℝ} {n : ℕ}
    (hgrowth : ∀ᶠ w in cocompact ℂ, ‖f w‖ ≤ A * ‖w‖ ^ n) :
    ∃ H : Polynomial ℂ, ∀ w : ℂ, f w = H.eval w := by
  rw [← Metric.cobounded_eq_cocompact] at hgrowth
  obtain ⟨R, _, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hgrowth
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuous.continuousOn
  let M : ℝ := max 0 (max C A)
  have hM : 0 ≤ M := le_max_left _ _
  apply Submission.Obl.backward_invariant_entire_correspondence_algebraic.exists_polynomial_of_growth hf
    (A := M) (D := n)
  intro w
  by_cases hw : ‖w‖ ≤ R
  · calc ‖f w‖ ≤ C := hC w (mem_closedBall_zero_iff.mpr hw)
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ M * (1 + ‖w‖) ^ n := le_mul_of_one_le_right hM (one_le_pow₀ (by linarith [norm_nonneg w]))
  · calc ‖f w‖ ≤ A * ‖w‖ ^ n := hR (by simpa using hw)
      _ ≤ M * (1 + ‖w‖) ^ n :=
        mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
          (pow_le_pow_left₀ (norm_nonneg w) (by linarith : ‖w‖ ≤ 1 + ‖w‖) n) (by positivity) hM

/-- An entire function meromorphic at infinity is a polynomial. -/
theorem entire_meromorphic_at_infinity_polynomial {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hm : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    ∃ H : Polynomial ℂ, ∀ w : ℂ, f w = H.eval w := by
  obtain ⟨n, hn⟩ := hm
  let C : ℝ := ‖(0 : ℂ) ^ n * f 0‖ + 1
  have hb : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w ^ n * f w⁻¹‖ ≤ C := by
    have ht := hn.continuousAt.norm.tendsto.eventually
      (gt_mem_nhds (lt_add_one ‖((0 : ℂ) - 0) ^ n • f (0 : ℂ)⁻¹‖))
    simpa only [sub_zero, smul_eq_mul, inv_zero] using ht.mono (fun _ h => h.le)
  have hiInf : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  apply entire_polynomial_of_eventual_growth hf (A := C) (n := n)
  filter_upwards [(hiInf.mono_right nhdsWithin_le_nhds).eventually hb,
    hiInf.eventually self_mem_nhdsWithin] with w hw hw0
  have hwne : w ≠ 0 := by simpa using hw0
  simp only [inv_inv] at hw
  calc
    ‖f w‖ = ‖(w⁻¹) ^ n * f w‖ * ‖w‖ ^ n := by
      rw [norm_mul, norm_pow, norm_inv, inv_pow]
      field_simp [norm_ne_zero_iff.mpr hwne]
    _ ≤ C * ‖w‖ ^ n := mul_le_mul_of_nonneg_right hw (by positivity)

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
