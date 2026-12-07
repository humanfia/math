import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameBootstrap
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.ModelTransport

/-! Higher-order frame estimates in an arbitrary two-dimensional model space. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem model_interior_jets_of_first_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {Ω : Set E} (hΩ : IsOpen Ω)
    (A₁ A₂ b : E → E) (K : E → ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ Ω) (hA₂ : ContDiffOn ℝ ∞ A₂ Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hlin : ∀ z ∈ Ω, LinearIndependent ℝ ![A₁ z, A₂ z])
    (k : ℝ) (f : ℝ → E → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ω))
    (hbound : ∃ C : ℝ, ∀ t > 0, ∀ z ∈ Ω, |f t z| ≤ C)
    (hfirst : ∃ C : ℝ, ∀ t : ℝ, 1 / 2 ≤ t → ∀ z ∈ Ω, ‖fderiv ℝ (f t) z‖ ≤ C)
    (hflow : ∀ t > 0, ∀ z ∈ Ω,
      deriv (fun s => f s z) t = k + Real.exp (-2 * f t z) *
        (fderiv ℝ (fderiv ℝ (f t)) z (A₁ z) (A₁ z) +
          fderiv ℝ (fderiv ℝ (f t)) z (A₂ z) (A₂ z) + fderiv ℝ (f t) z (b z) - K z)) :
    ∀ z₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z₀ r ⊆ Ω ∧
      ∀ m : ℕ, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ z ∈ Metric.ball z₀ r,
        ‖iteratedFDeriv ℝ m (f t) z‖ ≤ B := by
  intro z₀ hz₀
  obtain ⟨e⟩ : Nonempty (R2 ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simpa [R2] using hdim.symm)
  let Ω' := e ⁻¹' Ω
  let A₁' : R2 → R2 := fun z => e.symm (A₁ (e z))
  let A₂' : R2 → R2 := fun z => e.symm (A₂ (e z))
  let b' : R2 → R2 := fun z => e.symm (b (e z))
  let K' : R2 → ℝ := K ∘ e
  let f' : ℝ → R2 → ℝ := fun t => f t ∘ e
  have hΩ' : IsOpen Ω' := hΩ.preimage e.continuous
  have hs (A : E → E) (hA : ContDiffOn ℝ ∞ A Ω) :
      ContDiffOn ℝ ∞ (fun z : R2 => e.symm (A (e z))) Ω' :=
    e.symm.contDiff.comp_contDiffOn (hA.comp e.contDiff.contDiffOn (fun _ hz => hz))
  have hK' : ContDiffOn ℝ ∞ K' Ω' :=
    hK.comp e.contDiff.contDiffOn (fun _ hz => hz)
  have hlin' : ∀ z ∈ Ω', LinearIndependent ℝ ![A₁' z, A₂' z] := by
    intro z hz
    convert! (hlin (e z) hz).map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective) using 1
    ext i
    fin_cases i <;> rfl
  have hf' : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => f' p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ω') :=
    hf.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)).contDiffOn
      (fun _ hp => ⟨hp.1, hp.2⟩)
  have hbound' : ∃ C : ℝ, ∀ t > 0, ∀ z ∈ Ω', |f' t z| ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, fun t ht z hz => hC t ht (e z) hz⟩
  have hflow' : ∀ t > 0, ∀ z ∈ Ω',
      deriv (fun s => f' s z) t = k + Real.exp (-2 * f' t z) *
        (fderiv ℝ (fderiv ℝ (f' t)) z (A₁' z) (A₁' z) +
          fderiv ℝ (fderiv ℝ (f' t)) z (A₂' z) (A₂' z) +
          fderiv ℝ (f' t) z (b' z) - K' z) := by
    intro t ht z hz
    dsimp only [f', A₁', A₂', b', K']
    rw [hessian_comp_equiv, hessian_comp_equiv, e.comp_right_fderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] using hflow t ht (e z) hz
  have hfirst' : ∃ C : ℝ, ∀ t : ℝ, 1 / 2 ≤ t → ∀ z ∈ Ω',
      ‖fderiv ℝ (f' t) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hfirst
    refine ⟨C * ‖e.toContinuousLinearMap‖, ?_⟩
    intro t ht z hz
    rw [show f' t = f t ∘ e from rfl, e.comp_right_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC t ht (e z) hz) (norm_nonneg _))
  obtain ⟨r, hr, hrΩ, hjets⟩ := frame_interior_jets_of_first_bound hΩ' A₁' A₂' b' K'
    (hs A₁ hA₁) (hs A₂ hA₂) (hs b hb) hK' hlin' k f' hf' hbound' hfirst' hflow'
    (e.symm z₀) (by simpa only [Ω', mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz₀)
  have hV : e.symm ⁻¹' Metric.ball (e.symm z₀) r ∈ 𝓝 z₀ :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  obtain ⟨s, hspos, hsV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨s, hspos, ?_, ?_⟩
  · intro z hz
    have h := hrΩ (Metric.ball_subset_closedBall (hsV hz))
    simpa only [Ω', mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using h
  · intro m
    obtain ⟨B, hB⟩ := hjets m
    refine ⟨B * ‖e.symm.toContinuousLinearMap‖ ^ m, ?_⟩
    intro t ht z hz
    have h1 := norm_iteratedFDeriv_comp_equiv_le e.symm (f' t) z m
    have h2 := mul_le_mul_of_nonneg_right
      (hB t ht (e.symm z) (hsV (Metric.ball_subset_closedBall hz)))
      (show 0 ≤ ‖e.symm.toContinuousLinearMap‖ ^ m by positivity)
    have h1' : ‖iteratedFDeriv ℝ m (f t) z‖ ≤
        ‖iteratedFDeriv ℝ m (f' t) (e.symm z)‖ * ‖e.symm.toContinuousLinearMap‖ ^ m := by
      simpa only [f', Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h1
    exact h1'.trans h2

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
