import Submission.Obl.Root.GaussianOriginBound
import Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.Representative

open MeasureTheory Filter Topology InnerProductSpace
namespace Submission.Obl.Root
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma potential_difference_eq_integral_fderiv {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) :
    φ x - φ 0 = ∫ t in (0 : ℝ)..1, fderiv ℝ φ (t • x) x := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => φ (t • x)) (fderiv ℝ φ (t • x) x) t := by
    simpa only [one_smul, id_eq, Function.comp_def] using ((hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
  have hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ φ (t • x) x) volume 0 1 :=
    (((hφ.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).intervalIntegrable _ _
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi).symm

lemma exists_convex_potential_of_locallyUniform_gradients
    {φ : ℕ → E → ℝ} {F : E → E}
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hconvex : ∀ n, ConvexOn ℝ Set.univ (φ n))
    (hF : Continuous F) (hlim : TendstoLocallyUniformly (fun n => gradient (φ n)) F atTop) :
    ∃ ψ : E → ℝ, ContDiff ℝ 1 ψ ∧ ConvexOn ℝ Set.univ ψ ∧ gradient ψ = F := by
  let D := fun x => (toDual ℝ E) (F x)
  let Dn := fun n x => (toDual ℝ E) (gradient (φ n) x)
  have hd (n x) : HasFDerivAt (fun y => φ n y - φ n 0) (Dn n x) x := by
    simpa only [Dn, toDual_gradient] using
      ((hφ n).differentiable one_ne_zero).differentiableAt.hasFDerivAt.sub_const (φ n 0)
  have hD : Continuous D := (toDual ℝ E).continuous.comp hF
  have hDlim : TendstoLocallyUniformly Dn D atTop :=
    (toDual ℝ E).isometry.uniformContinuous.comp_tendstoLocallyUniformly hlim
  have hzero : ∀ᵐ x ∂Measure.dirac (0 : E),
      Tendsto (fun n => φ n x - φ n 0) atTop (𝓝 (0 : ℝ)) := by simp
  obtain ⟨ψ, hψ, hψzero, hψD⟩ :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.representative_of_locally_uniform_derivatives
      (μ := Measure.dirac (0 : E)) (f := fun _ => (0 : ℝ)) hd hD hDlim hzero
  have hψ0 : ψ 0 = 0 := by
    change (∀ᵐ x ∂Measure.dirac (0 : E), ψ x = 0) at hψzero
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hψzero
  have hvalues (x : E) : Tendsto (fun n => φ n x - φ n 0) atTop (𝓝 (ψ x)) := by
    have hlin : TendstoLocallyUniformly
        (fun n (t : ℝ) => Dn n (t • x) x) (fun t : ℝ => D (t • x) x) atTop :=
      (ContinuousLinearMap.apply ℝ ℝ x).uniformContinuous.comp_tendstoLocallyUniformly
        (hDlim.comp (fun t : ℝ => t • x) (continuous_id.smul continuous_const))
    have hcont (n) : Continuous (fun t : ℝ => Dn n (t • x) x) := by
      simp only [Dn, toDual_gradient]
      exact (((hφ n).continuous_fderiv one_ne_zero).comp
        (continuous_id.smul continuous_const)).clm_apply continuous_const
    have hi := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (Filter.Eventually.of_forall fun n => (hcont n).continuousOn)
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hlin) _ isCompact_uIcc)
    simp only [Dn, toDual_gradient] at hi
    simp_rw [← potential_difference_eq_integral_fderiv (hφ _),
      ← hψD, ← potential_difference_eq_integral_fderiv hψ, hψ0, sub_zero] at hi
    exact hi
  refine ⟨ψ, hψ, ?_, ?_⟩
  · apply isClosed_setOfPred_convexOn.mem_of_tendsto (tendsto_pi_nhds.2 hvalues)
    apply Filter.Eventually.of_forall
    intro n
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := (hconvex n).2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    nlinarith [congrArg (fun t : ℝ => t * φ n 0) hab]
  · funext x
    apply (toDual ℝ E).injective
    rw [toDual_gradient, hψD]
end Submission.Obl.Root
