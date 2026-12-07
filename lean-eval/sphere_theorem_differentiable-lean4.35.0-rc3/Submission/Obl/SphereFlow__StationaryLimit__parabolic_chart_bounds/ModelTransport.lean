import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Reduction

/-! Transport of the scalar estimate between finite-dimensional models. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_comp_equiv (e : F ≃L[ℝ] E) (f : E → ℝ) (x : F) (m : ℕ) :
    iteratedFDeriv ℝ m (f ∘ e) x =
      (iteratedFDeriv ℝ m f (e x)).compContinuousLinearMap (fun _ => e.toContinuousLinearMap) := by
  simpa only [preimage_univ, iteratedFDerivWithin_univ] using
    e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e x)) m

theorem hessian_comp_equiv (e : F ≃L[ℝ] E) (f : E → ℝ) (x v w : F) :
    fderiv ℝ (fderiv ℝ (f ∘ e)) x v w =
      fderiv ℝ (fderiv ℝ f) (e x) (e v) (e w) := by
  have h := congrArg (fun T : F [×2]→L[ℝ] ℝ => T ![v, w])
    (iteratedFDeriv_comp_equiv e f x 2)
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearEquiv.coe_coe] using h

theorem norm_iteratedFDeriv_comp_equiv_le (e : F ≃L[ℝ] E) (f : E → ℝ) (x : F) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (f ∘ e) x‖ ≤
      ‖iteratedFDeriv ℝ m f (e x)‖ * ‖e.toContinuousLinearMap‖ ^ m := by
  rw [iteratedFDeriv_comp_equiv]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ m f (e x)).norm_compContinuousLinearMap_le
      (fun _ : Fin m => e.toContinuousLinearMap)

/-- The scalar interior estimate is invariant under a continuous linear change
of model space, including the fixed neighbourhood for all derivative orders. -/
theorem scalarInteriorEstimate_transport (e : F ≃L[ℝ] E)
    (hreg : ScalarInteriorEstimate F) : ScalarInteriorEstimate E := by
  intro hdim Ω hΩ A₁ A₂ b K₀ hA₁ hA₂ hb hK₀ hlin k f hf hbound hflow z₀ hz₀
  let Ω' := e ⁻¹' Ω
  let A₁' : F → F := fun z => e.symm (A₁ (e z))
  let A₂' : F → F := fun z => e.symm (A₂ (e z))
  let b' : F → F := fun z => e.symm (b (e z))
  let K₀' : F → ℝ := K₀ ∘ e
  let f' : ℝ → F → ℝ := fun t => f t ∘ e
  have hΩ' : IsOpen Ω' := hΩ.preimage e.continuous
  have hs (A : E → E) (hA : ContDiffOn ℝ ∞ A Ω) :
      ContDiffOn ℝ ∞ (fun z : F => e.symm (A (e z))) Ω' :=
    e.symm.contDiff.comp_contDiffOn (hA.comp e.contDiff.contDiffOn (fun _ hz => hz))
  have hK' : ContDiffOn ℝ ∞ K₀' Ω' :=
    hK₀.comp e.contDiff.contDiffOn (fun _ hz => hz)
  have hlin' : ∀ z ∈ Ω', LinearIndependent ℝ ![A₁' z, A₂' z] := by
    intro z hz
    convert! (hlin (e z) hz).map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective) using 1
    ext i
    fin_cases i <;> rfl
  have hf' : ContDiffOn ℝ ∞ (fun p : ℝ × F => f' p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ω') :=
    hf.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)).contDiffOn
      (fun _ hp => ⟨hp.1, hp.2⟩)
  have hbound' : ∃ C : ℝ, ∀ t > 0, ∀ z ∈ Ω', |f' t z| ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, fun t ht z hz => hC t ht (e z) hz⟩
  have hflow' : ∀ t > 0, ∀ z ∈ Ω',
      deriv (fun s => f' s z) t = k + Real.exp (-2 * f' t z) *
        (fderiv ℝ (fderiv ℝ (f' t)) z (A₁' z) (A₁' z) +
          fderiv ℝ (fderiv ℝ (f' t)) z (A₂' z) (A₂' z) +
          fderiv ℝ (f' t) z (b' z) - K₀' z) := by
    intro t ht z hz
    dsimp only [f', A₁', A₂', b', K₀']
    rw [hessian_comp_equiv, hessian_comp_equiv, e.comp_right_fderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] using hflow t ht (e z) hz
  have hdim' : Module.finrank ℝ F = 2 := e.toLinearEquiv.finrank_eq.trans hdim
  obtain ⟨r, hr, hrΩ, hjets⟩ := hreg hdim' Ω' hΩ' A₁' A₂' b' K₀'
    (hs A₁ hA₁) (hs A₂ hA₂) (hs b hb) hK' hlin' k f' hf' hbound' hflow'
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
