import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ArgIncrement

/-!
# Holomorphic logarithms obtained by moving a cut to infinity

If a continuous path avoids a bounded open set and joins `a` to a point
farther from the origin than that entire set, homotopy lifting for `exp`
produces a holomorphic logarithm of `z-a` on the set. No simple-connectivity
or Jordan-curve theorem is needed.
-/

open Complex Set Filter Topology Function Metric
open scoped unitInterval

namespace Submission.Obl.attachment_periodic_access_height

/-- Any continuous logarithm of a holomorphic function on an open set is
holomorphic. The proof uses the analytic local inverse of the exponential. -/
lemma differentiableOn_of_continuousOn_exp {D : Set ℂ} (hD : IsOpen D)
    {L f : ℂ → ℂ} (hL : ContinuousOn L D) (hf : DifferentiableOn ℂ f D)
    (he : ∀ z ∈ D, Complex.exp (L z) = f z) : DifferentiableOn ℂ L D := by
  intro z hz
  have hc : ContinuousAt L z := hL.continuousAt (hD.mem_nhds hz)
  have hx := Complex.hasStrictDerivAt_exp (L z)
  have hn := Complex.exp_ne_zero (L z)
  let q := hx.localInverse Complex.exp (Complex.exp (L z)) (L z) hn
  have hq := hx.to_localInverse hn
  change HasStrictDerivAt q (Complex.exp (L z))⁻¹ (Complex.exp (L z)) at hq
  rw [he z hz] at hq
  have hd : DifferentiableAt ℂ (fun w => q (f w)) z :=
    hq.hasDerivAt.differentiableAt.comp z (hf.differentiableAt (hD.mem_nhds hz))
  have hloc : (fun w => q (f w)) =ᶠ[𝓝 z] L := by
    filter_upwards [hc.eventually (hx.eventually_left_inverse hn), hD.mem_nhds hz] with w hw hwD
    change q (Complex.exp (L w)) = L w at hw
    rwa [he w hwD] at hw
  exact (hd.congr_of_eventuallyEq hloc.symm).differentiableWithinAt

/-- A path of cuts avoiding `D` transports the elementary logarithm at the far
endpoint back to a logarithm with pole at the initial endpoint. -/
theorem exists_holomorphic_log_of_cut_path {D : Set ℂ} (hD : IsOpen D)
    (ρ : C(unitInterval, ℂ)) (havoid : ∀ t, ρ t ∉ D)
    (hfar : ∀ z ∈ D, ‖z‖ < ‖ρ 1‖) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L D ∧
      ∀ z ∈ D, Complex.exp (L z) = z - ρ 0 := by
  classical
  by_cases hne : D.Nonempty
  swap
  · refine ⟨fun _ => 0, differentiableOn_const _, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim
  obtain ⟨z₀, hz₀⟩ := hne
  have hb : ρ 1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg z₀).trans_lt (hfar z₀ hz₀))
  have hslit : ∀ z : D, 1 - (z : ℂ) / ρ 1 ∈ Complex.slitPlane := by
    intro z
    apply mem_slitPlane_of_norm_sub_one_lt
    rw [show (1 - (z : ℂ) / ρ 1) - 1 = -((z : ℂ) / ρ 1) by ring, norm_neg,
      norm_div, div_lt_one (norm_pos_iff.mpr hb)]
    exact hfar z z.property
  let L₀ : C(D, ℂ) :=
    ⟨fun z => Complex.log (-ρ 1) + Complex.log (1 - (z : ℂ) / ρ 1),
      continuous_const.add ((continuous_const.sub
        (continuous_subtype_val.div_const (ρ 1))).clog hslit)⟩
  have hL₀ (z : D) : Complex.exp (L₀ z) = (z : ℂ) - ρ 1 := by
    rw [show L₀ z = Complex.log (-ρ 1) + Complex.log (1 - (z : ℂ) / ρ 1) by rfl,
      Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hb),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit z))]
    field_simp
    ring
  let H : C(unitInterval × D, {w : ℂ // w ≠ 0}) :=
    ⟨fun p => ⟨(p.2 : ℂ) - ρ (unitInterval.symm p.1),
      sub_ne_zero.mpr (fun h => havoid _ (h ▸ p.2.property))⟩, by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_snd).sub
        (ρ.continuous.comp (unitInterval.continuous_symm.comp continuous_fst))⟩
  have hstart (z : D) : H (0, z) = ⟨Complex.exp (L₀ z), Complex.exp_ne_zero _⟩ := by
    apply Subtype.ext
    simpa only [H, ContinuousMap.coe_mk, unitInterval.symm_zero] using (hL₀ z).symm
  let lift : C(unitInterval × D, ℂ) := Complex.isCoveringMap_exp.liftHomotopy H L₀ hstart
  let L : ℂ → ℂ := fun z => if hz : z ∈ D then lift (1, ⟨z, hz⟩) else 0
  have hcont : ContinuousOn L D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh : Continuous (fun z : D => lift (1, z)) :=
      lift.continuous.comp (continuous_const.prodMk continuous_id)
    apply hh.congr
    intro z
    simp [L]
  have hlog : ∀ z ∈ D, Complex.exp (L z) = z - ρ 0 := by
    intro z hz
    have hh := congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H L₀ hstart) (1, ⟨z, hz⟩))
    simpa only [Function.comp_def, H, ContinuousMap.coe_mk, unitInterval.symm_one,
      L, dite_eq_left hz] using hh
  exact ⟨L, differentiableOn_of_continuousOn_exp hD hcont
    (differentiableOn_id.sub_const _) hlog, hlog⟩

/-- In particular, there is a holomorphic square-root branch of `z-a`. -/
theorem exists_holomorphic_sqrt_of_cut_path {D : Set ℂ} (hD : IsOpen D)
    (ρ : C(unitInterval, ℂ)) (havoid : ∀ t, ρ t ∉ D)
    (hfar : ∀ z ∈ D, ‖z‖ < ‖ρ 1‖) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s D ∧ ∀ z ∈ D, s z ^ 2 = z - ρ 0 := by
  obtain ⟨L, hL, he⟩ := exists_holomorphic_log_of_cut_path hD ρ havoid hfar
  refine ⟨fun z => Complex.exp (L z / 2),
    Complex.differentiable_exp.comp_differentiableOn (hL.div_const _), ?_⟩
  intro z hz
  rw [pow_two, ← Complex.exp_add, add_halves, he z hz]

end Submission.Obl.attachment_periodic_access_height
