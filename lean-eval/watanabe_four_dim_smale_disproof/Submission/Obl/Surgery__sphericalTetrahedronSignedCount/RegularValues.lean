import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.RatioMeasure
import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.RegularFibers

/-!
# Finite regular preimages almost everywhere

The derivative of a unit edge direction is perpendicular to the direction.
Together with the three rows used in the Jacobian, this controls all four
coordinates of the derivative. Sard's lemma can thus be applied in a single
product of projective coordinate charts, whose complement has measure zero.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Submission.Lib.TetrahedronDegree Submission.Lib.TetrahedronIntegral
open Submission.Lib.DiskAngular
open Set Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop}

theorem isOpen_configurationInterior : IsOpen configurationInterior := by
  have hc (i : Fin 4) : Continuous (fun z ↦ vertex z i) := by unfold vertex; fun_prop
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hq : ∀ᶠ z' in 𝓝 z, parameter z' ∈ Ioo 0 1 ×ˢ Ioo 0 1 :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (by unfold parameter; fun_prop)).mem_nhds hz.1
  have hv (i j : Fin 4) : ∀ᶠ z' in 𝓝 z, i ≠ j → vertex z' i ≠ vertex z' j := by
    by_cases hij : i = j
    · simp [hij]
    · have h : ∀ᶠ a in 𝓝 z, vertex a i ≠ vertex a j := (isOpen_ne_fun (hc i) (hc j)).mem_nhds (hz.2.ne hij)
      exact h.mono fun _ ha _ ↦ ha
  filter_upwards [hq,eventually_all.mpr (fun i ↦ eventually_all.mpr (hv i))] with z' hp hv'
  exact ⟨hp, fun ⦃i j⦄ h ↦ by by_contra hn; exact hv' i j hn h⟩

theorem norm_edgeMap (G : DirectionMap p) {z : Total} (hz : z ∈ configurationInterior)
    (e : Fin 6) : ‖edgeMap G e z‖ = 1 := by
  let w := edgeProjection e z
  have hne : w.2.1 ≠ w.2.2 := hz.2.ne (vertices_ne e)
  exact G.unit (Submission.Obl.Configuration__existsClutchingPropagator.pairPolar w)
    ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩ (norm_nonneg _)
    (NormedSpace.norm_normalize (sub_ne_zero.mpr hne.symm))

theorem edge_tangent (G : DirectionMap p) {z : Total} (hz : z ∈ configurationInterior)
    (e : Fin 6) (w : Total) : inner ℝ (edgeMap G e z) (fderiv ℝ (edgeMap G e) z w) = 0 := by
  have hd := ((smooth_edgeMap G hz e).differentiableAt (by simp)).hasFDerivAt.norm_sq
  have he : (fun x ↦ ‖edgeMap G e x‖ ^ 2) =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [isOpen_configurationInterior.mem_nhds hz] with x hx
    simp [norm_edgeMap G hx e]
  have h := congrArg (fun L : Total →L[ℝ] ℝ ↦ L w)
    (hd.fderiv.symm.trans (he.fderiv_eq.trans (hasFDerivAt_const (1 : ℝ) z).fderiv))
  simpa [two_smul] using h

/-- A zero of the frozen determinant gives a common nonzero kernel vector
for the six full Euclidean edge differentials. -/
theorem ker_of_jacobian_eq_zero (G : DirectionMap p) {z : Total} (hz : z ∈ configurationInterior)
    (hzero : jacobian G z = 0) : ∃ w : Total, w ≠ 0 ∧ ∀ e, fderiv ℝ (edgeMap G e) z w = 0 := by
  let u (e : Fin 6) := edgeMap G e z
  let F := projected G u
  have hd : (fderiv ℝ F z).det = 0 := (det_projected G hz fun _ ↦ rfl).trans hzero
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
  change fderiv ℝ F z w = 0 at hw
  refine ⟨w,hw0,?_⟩
  intro e
  let v := fderiv ℝ (edgeMap G e) z w
  have ht (j : Fin 3) : inner ℝ (sphereFrame (u e) j) v = 0 := by
    let i := finProdFinEquiv (e,j)
    let C : Total →L[ℝ] ℝ := EuclideanSpace.proj i
    let B := innerSL ℝ (sphereFrame (u e) j)
    have he : C ∘ F = B ∘ edgeMap G e := by
      funext a
      simp [C,F,B,projected,i]
    have h₁ := (C.hasFDerivAt.comp z ((smooth_projected G u hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h₂ := (B.hasFDerivAt.comp z ((smooth_edgeMap G hz e).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [he] at h₁
    have h := congrArg (fun L : Total →L[ℝ] ℝ ↦ L w) (h₂.symm.trans h₁)
    change inner ℝ (sphereFrame (u e) j) v = C (fderiv ℝ F z w) at h
    simpa only [hw,map_zero] using h
  let f := Matrix.vecCons (u e) (sphereFrame (u e))
  have ho : Orthonormal ℝ f := sphereFrame_orthonormal (norm_edgeMap G hz e)
  let b := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have ha : ∀ i, inner ℝ (f i) v = 0 := Fin.cases (edge_tangent G hz e w) ht
  have hb : (b : Fin 4 → E) = f := OrthonormalBasis.coe_mk _ _
  change v = 0
  simpa only [hb, ha, zero_smul, Finset.sum_const_zero] using (b.sum_repr' v).symm

private abbrev Target := Fin 6 → Triple

private def sourceEquiv : Target ≃L[ℝ] Total :=
  ContinuousLinearEquiv.ofFinrankEq (by norm_num [Target, Triple, Module.finrank_pi_fintype])

private def ratioMap (G : DirectionMap p) (v : Target) (e : Fin 6) : Triple :=
  ratios (edgeMap G e (sourceEquiv v))

private theorem ratios_diff {u : E} (h : u 0 ≠ 0) : DifferentiableAt ℝ ratios u := by
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℝ (fun x : E ↦ x i.succ / x 0) u
  fun_prop

private theorem ae_avoid_ratio_critical (G : DirectionMap p) :
    ∀ᵐ y : Target, ∀ z ∈ configurationInterior,
      (∀ e, ratios (edgeMap G e z) = y e) → (∀ e, edgeMap G e z 0 ≠ 0) → jacobian G z ≠ 0 := by
  let s : Set Target := {v | sourceEquiv v ∈ configurationInterior ∧
    (∀ e, edgeMap G e (sourceEquiv v) 0 ≠ 0) ∧ jacobian G (sourceEquiv v) = 0}
  let D (v : Target) (e : Fin 6) :=
    (fderiv ℝ ratios (edgeMap G e (sourceEquiv v))).comp
      ((fderiv ℝ (edgeMap G e) (sourceEquiv v)).comp sourceEquiv.toContinuousLinearMap)
  have hd (v : Target) (hv : v ∈ s) :
      HasFDerivAt (ratioMap G) (ContinuousLinearMap.pi (D v)) v := by
    apply hasFDerivAt_pi.mpr
    intro e
    exact (ratios_diff (hv.2.1 e)).hasFDerivAt.comp v
      (((smooth_edgeMap G hv.1 e).differentiableAt (by simp)).hasFDerivAt.comp v sourceEquiv.hasFDerivAt)
  have hzero (v : Target) (hv : v ∈ s) : (ContinuousLinearMap.pi (D v)).det = 0 := by
    obtain ⟨w,hw,hker⟩ := ker_of_jacobian_eq_zero G hv.1 hv.2.2
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨sourceEquiv.symm w, ?_, fun h ↦ hw (sourceEquiv.symm.injective (h.trans sourceEquiv.symm.map_zero.symm))⟩
    change ContinuousLinearMap.pi (D v) (sourceEquiv.symm w) = 0
    ext1 e
    simp [D, hker]
  have hnull := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume : Measure Target)
    (fun v hv ↦ (hd v hv).hasFDerivWithinAt) hzero
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy z hz hzy hnr hj
  apply hy
  refine ⟨sourceEquiv.symm z, ?_, ?_⟩
  · change sourceEquiv (sourceEquiv.symm z) ∈ configurationInterior ∧ _
    simpa [s] using (show z ∈ configurationInterior ∧ _ from ⟨hz,hnr,hj⟩)
  · funext e
    simpa [ratioMap] using hzy e

/-- Almost every spherical tuple is a regular value in the six outward
sphere frames appearing in the signed count. -/
theorem ae_regular_value (G : DirectionMap p) :
    ∀ᵐ y ∂targetMeasure 6, ∀ z ∈ configurationInterior,
      (∀ e, edgeMap G e z = (y e).val) → jacobian G z ≠ 0 := by
  have h0 : ∀ᵐ x : Sphere ∂sphereMeasure, x.val 0 ≠ 0 := by
    let L : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
    apply ae_avoid_submodule L.ker
    intro htop
    have h := LinearMap.ker_eq_top.mp htop
    have he := congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f (WithLp.toLp 2 ![1,0,0,0])) h
    norm_num [L] at he
  have hAll := eventually_all.mpr (fun e : Fin 6 ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 6 ↦ sphereMeasure) (i := e)).eventually h0)
  filter_upwards [hAll, tupleRatios_quasiMeasurePreserving.ae (ae_avoid_ratio_critical G)] with y hn hy z hz he
  exact hy z hz (fun e ↦ congrArg ratios (he e)) (fun e ↦ he e ▸ hn e)

/-- The finite regular preimage part of the frozen signed-count property,
for every loop and every admissible powered direction. -/
theorem ae_finite_regular_fiber (G : DirectionMap p) :
    ∀ᵐ y ∂targetMeasure 6, ∃ s : Finset Total,
      (∀ z, z ∈ s ↔ z ∈ configurationInterior ∧ ∀ e, edgeMap G e z = (y e).val) ∧
      ∀ z ∈ s, jacobian G z ≠ 0 := by
  classical
  filter_upwards [ae_nonexceptional,ae_regular_value G] with y hy hreg
  have hf := finite_regular_fiber G (fun e ↦ (y e).val) hy hreg
  exact ⟨hf.toFinset, fun _ ↦ hf.mem_toFinset, fun _ h ↦
    hreg _ (hf.mem_toFinset.mp h).1 (hf.mem_toFinset.mp h).2⟩

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
