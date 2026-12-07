import Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes.Ends
import Submission.Lib.SectorCutoffIntegration

/-!
# Weighted Stokes on the Cartesian clutching cylinder

For every fixed cutoff the difference between the two weighted end integrals
equals the integral of the cutoff error over configurations. An absolute
error integral tending to zero therefore identifies the given end integrals.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

open Submission.Lib

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder

noncomputable section

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

def cylinderConfigurations : Set (Coord 19) :=
  {x | x 0 ∈ Icc 0 1 ∧ cartTail x ∈ configurations}

theorem measurableSet_cylinderConfigurations : MeasurableSet cylinderConfigurations := by
  change MeasurableSet (((fun x : Coord 19 ↦ x 0) ⁻¹' Icc 0 1) ∩ (cartTail ⁻¹' configurations))
  exact (measurableSet_Icc.preimage (by fun_prop)).inter
    (TetrahedronLocalization.measurableSet_configurations.preimage (by unfold cartTail; fun_prop))

def cutoffError (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) : ℝ :=
  extDeriv (weightedGraph m A cartParam cartVertices) x coordinateFrame

def endIntegral (m : ℕ) (w : Propagator p) : ℝ :=
  ∫ z in configurations, weight m (vertex z) * density w.form z

private theorem box_integral_error {A : ThreeForm (ℝ × PolarChart)} {B₀ B₁ : ThreeForm PolarChart}
    (h₀ : EndTrace A 0 B₀) (h₁ : EndTrace A 1 B₁) (m : ℕ) {R : ℝ} (hR : Real.exp (m : ℝ) ≤ R)
    (hsmooth : ∀ x ∈ Icc (lowerBound R) (upperBound R), ContDiffAt ℝ ∞ (weightedGraph m A cartParam cartVertices) x)
    (hside : ∀ {i : Fin 19}, i = 1 ∨ i = 2 → ∀ {c : ℝ}, c = 0 ∨ c = 1 →
      faceIntegral (lowerBound R) (upperBound R) (weightedGraph m A cartParam cartVertices) i c = 0) :
    (∫ x in openBox (lowerBound R) (upperBound R), cutoffError m A x) =
      (∫ z in configurations, weight m (vertex z) * density B₁ z) -
      (∫ z in configurations, weight m (vertex z) * density B₀ z) := by
  let F := faceIntegral (lowerBound R) (upperBound R) (weightedGraph m A cartParam cartVertices)
  have hpos : 0 ≤ R := (Real.exp_pos _).le.trans hR
  have he (i : Fin 19) (hi : i ≠ 0) : F i (upperBound R i) - F i (lowerBound R i) = 0 := by
    by_cases h : i = 1 ∨ i = 2
    · have hsmall : i.val < 3 := by rcases h with rfl | rfl <;> decide
      rw [show upperBound R i = 1 by simp [upperBound, hsmall], show lowerBound R i = 0 by simp [lowerBound, hsmall]]
      exact sub_eq_zero.mpr ((hside h (Or.inr rfl)).trans (hside h (Or.inl rfl)).symm)
    · have hi' : 3 ≤ i.val := by omega
      have hu : F i (upperBound R i) = 0 := distant_face_zero m A hR i hi'
        (by simp [upperBound, not_lt.mpr hi', abs_of_nonneg hpos])
      have hl : F i (lowerBound R i) = 0 := distant_face_zero m A hR i hi'
        (by simp [lowerBound, not_lt.mpr hi', abs_of_nonneg hpos])
      rw [hu, hl, sub_zero]
  calc
    _ = ∑ i : Fin 19, (-1 : ℝ) ^ i.val * (F i (upperBound R i) - F i (lowerBound R i)) :=
      (box_stokes_of_smooth _ _ (lower_le_upper hpos) _ hsmooth).symm
    _ = F 0 (upperBound R 0) - F 0 (lowerBound R 0) := by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by rw [he i hi, mul_zero]) (by simp)]
      simp
    _ = _ := congrArg₂ (· - ·) (end_face_integral h₁ m hR) (end_face_integral h₀ m hR)

private theorem extDeriv_const_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ} (x : X) :
    extDeriv (fun _ : X ↦ (0 : X [⋀^Fin k]→L[ℝ] ℝ)) x = 0 := by
  have hz : HasFDerivAt (fun _ : X ↦ (0 : X [⋀^Fin k]→L[ℝ] ℝ)) (0 : X →L[ℝ] X [⋀^Fin k]→L[ℝ] ℝ) x :=
    hasFDerivAt_const _ _
  rw [extDeriv, hz.fderiv]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ).map_zero

private theorem error_zero_of_weight {m : ℕ} (A : ThreeForm (ℝ × PolarChart)) {x : Coord 19}
    (hw : (fun y ↦ weight m (cartVertices y)) =ᶠ[𝓝 x] (fun _ ↦ 0)) : cutoffError m A x = 0 := by
  have hh : weightedGraph m A cartParam cartVertices =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [hw] with y hy
    rw [weightedGraph_eq, hy, zero_smul]
  have he := hh.extDeriv_eq.trans (extDeriv_const_zero x)
  exact congrArg (fun z : Coord 19 [⋀^Fin 19]→L[ℝ] ℝ ↦ z coordinateFrame) he

theorem error_zero_on_collision (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) {x : Coord 19}
    (hc : ¬ Function.Injective (cartVertices x)) : cutoffError m A x = 0 :=
  error_zero_of_weight A (weight_zero_near_collision m (fun j ↦ (smooth_cartVertex j).continuous.continuousAt) hc)

theorem error_zero_at_infinity (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) {x : Coord 19} {j : Fin 4}
    (h : Real.exp (m : ℝ) < ‖cartVertices x j‖) : cutoffError m A x = 0 := by
  apply error_zero_of_weight
  filter_upwards [((smooth_cartVertex j).continuous.norm.continuousAt).eventually (lt_mem_nhds h)] with y hy
  exact weight_zero_at_infinity m hy.le

private theorem mem_box_of_vertex_bounds {R : ℝ} {x : Coord 19}
    (hx : x ∈ cylinderConfigurations) (hv : ∀ j, ‖cartVertices x j‖ ≤ R) :
    x ∈ Icc (lowerBound R) (upperBound R) := by
  have h (i : Fin 19) : lowerBound R i ≤ x i ∧ x i ≤ upperBound R i := by
    by_cases hi : i.val < 3
    · have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases he with rfl | rfl | rfl
      · simpa [lowerBound, upperBound] using (show x 0 ∈ Icc 0 1 from hx.1)
      · simpa [lowerBound, upperBound] using (show x 1 ∈ Icc 0 1 from hx.2.1.1)
      · simpa [lowerBound, upperBound] using (show x 2 ∈ Icc 0 1 from hx.2.1.2)
    · obtain ⟨j, hj⟩ := bound_by_vertex x i (le_of_not_gt hi)
      simpa [lowerBound, upperBound, hi] using abs_le.mp (hj.trans (hv j))
  exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩

/-- The original unweighted form is closed everywhere on the configured cylinder. -/
theorem cartesianGraph_closed (η : Extension H u v) {x : Coord 19} (hx : x ∈ cylinderConfigurations) :
    DifferentiableAt ℝ (cylinderGraphForm η.form (graphEdge cartParam cartVertices)) x ∧
      extDeriv (cylinderGraphForm η.form (graphEdge cartParam cartVertices)) x = 0 := by
  apply cylinderGraphForm_closed
  · intro i
    exact smooth_cartParam.contDiffAt.fst.prodMk (smooth_cartParam.contDiffAt.snd.prodMk
      ((smooth_cartVertex _).contDiffAt.prodMk (smooth_cartVertex _).contDiffAt))
  · intro i
    have hn : leftVertex i ≠ rightVertex i := by fin_cases i <;> decide
    exact ⟨hx.1, hx.2.1, hx.2.2.ne hn⟩

/-- Express the scalar error using the unweighted graph and the ten geometric
scales, as in the change-of-variables theorem on each sector. -/
theorem cutoffError_eq (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) :
    cutoffError m A x = extDeriv (fun y ↦ weight m (cartVertices y) •
      cylinderGraphForm A (graphEdge cartParam cartVertices) y) x coordinateFrame := by
  rw [cutoffError, funext (weightedGraph_eq m A cartParam cartVertices)]

/-- Absolute integrability of each fixed cutoff error on the whole cylinder. -/
theorem error_integrableOn_of_smooth {A : ThreeForm (ℝ × PolarChart)} (m : ℕ)
    (hA : ∀ x ∈ Icc (lowerBound (Real.exp (m : ℝ))) (upperBound (Real.exp (m : ℝ))),
      ContDiffAt ℝ ∞ (weightedGraph m A cartParam cartVertices) x) :
    IntegrableOn (fun x ↦ |cutoffError m A x|) cylinderConfigurations := by
  let R := Real.exp (m : ℝ)
  let K := Icc (lowerBound R) (upperBound R)
  let f (x : Coord 19) := |cutoffError m A x|
  have hc : ContinuousOn f K := ContinuousOn.abs
    ((ContinuousAlternatingMap.apply ℝ _ ℝ coordinateFrame).continuous.comp_continuousOn
      (fun x hx ↦ (continuousAt_extDeriv (hA x hx)).continuousWithinAt))
  have hi : Integrable (K.indicator f) := (hc.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  apply hi.integrableOn.congr_fun _ measurableSet_cylinderConfigurations
  intro x hx
  by_cases h : x ∈ K
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h]
    have hfar : ∃ j, R < ‖cartVertices x j‖ := by
      by_contra! h'
      exact h (mem_box_of_vertex_bounds hx h')
    obtain ⟨j, hj⟩ := hfar
    simp [error_zero_at_infinity m A hj]

theorem error_integrableOn (η : Extension H u v) (m : ℕ) :
    IntegrableOn (fun x ↦ |cutoffError m η.form x|) cylinderConfigurations :=
  error_integrableOn_of_smooth m fun _ hx ↦ smoothAt_weightedGraph m η smooth_cartParam.contDiffAt
    (fun j ↦ (smooth_cartVertex j).contDiffAt) (params_of_mem hx)

/-- The actual cutoff error is the entire discrepancy of the weighted ends.
No integration over artificial boundaries between charts enters this identity. -/
theorem integral_error_eq_end_sub_of_traces {A : ThreeForm (ℝ × PolarChart)} {B₀ B₁ : ThreeForm PolarChart}
    (hstart : EndTrace A 0 B₀) (hfinish : EndTrace A 1 B₁) (m : ℕ)
    (hsmooth : ∀ x ∈ Icc (lowerBound (Real.exp (m : ℝ))) (upperBound (Real.exp (m : ℝ))),
      ContDiffAt ℝ ∞ (weightedGraph m A cartParam cartVertices) x)
    (hside : ∀ {i : Fin 19}, i = 1 ∨ i = 2 → ∀ {c : ℝ}, c = 0 ∨ c = 1 →
      faceIntegral (lowerBound (Real.exp (m : ℝ))) (upperBound (Real.exp (m : ℝ)))
        (weightedGraph m A cartParam cartVertices) i c = 0) :
    (∫ x in cylinderConfigurations, cutoffError m A x) =
      (∫ z in configurations, weight m (vertex z) * density B₁ z) -
      (∫ z in configurations, weight m (vertex z) * density B₀ z) := by
  let R := Real.exp (m : ℝ)
  let K := Icc (lowerBound R) (upperBound R)
  have hbox : openBox (lowerBound R) (upperBound R) =ᵐ[volume] K := Measure.univ_pi_Ioo_ae_eq_Icc
  have h₁ : (∫ x in cylinderConfigurations, cutoffError m A x) =
      ∫ x in K ∩ cylinderConfigurations, cutoffError m A x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_cylinderConfigurations inter_subset_right
    rintro x ⟨hx, hn⟩
    have hfar : ∃ j, R < ‖cartVertices x j‖ := by
      by_contra! h
      exact hn ⟨mem_box_of_vertex_bounds hx h, hx⟩
    obtain ⟨j, hj⟩ := hfar
    exact error_zero_at_infinity m A hj
  have h₂ : (∫ x in K, cutoffError m A x) = ∫ x in K ∩ cylinderConfigurations, cutoffError m A x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left
    rintro x ⟨hx, hn⟩
    have hp := params_of_mem hx
    apply error_zero_on_collision
    intro hinj
    exact hn ⟨hx, hp.1, hp.2, hinj⟩
  exact (h₁.trans h₂.symm).trans ((setIntegral_congr_set hbox.symm).trans (box_integral_error hstart hfinish m (le_refl R) hsmooth hside))

theorem integral_error_eq_end_sub (η : Extension H u v) (m : ℕ) :
    (∫ x in cylinderConfigurations, cutoffError m η.form x) = endIntegral m v - endIntegral m u :=
  integral_error_eq_end_sub_of_traces η.start η.finish m
    (fun _ hx ↦ smoothAt_weightedGraph m η smooth_cartParam.contDiffAt
      (fun j ↦ (smooth_cartVertex j).contDiffAt) (params_of_mem hx))
    (fun {_} hi {_} hc ↦ square_face_zero η m _ hi hc)

/-- An absolute error estimate on the full cylinder implies equality of the
two unweighted integrals for the prescribed propagators. -/
theorem integral_eq_of_weighted_errors {A : ThreeForm (ℝ × PolarChart)} {B₀ B₁ : ThreeForm PolarChart}
    (hB₀ : IntegrableOn (density B₀) configurations) (hB₁ : IntegrableOn (density B₁) configurations)
    (hweighted : ∀ m, (∫ x in cylinderConfigurations, cutoffError m A x) =
      (∫ z in configurations, weight m (vertex z) * density B₁ z) -
      (∫ z in configurations, weight m (vertex z) * density B₀ z))
    (herror : Tendsto (fun m ↦ ∫ x in cylinderConfigurations, |cutoffError m A x|) atTop (𝓝 0)) :
    (∫ z in configurations, density B₀ z) = ∫ z in configurations, density B₁ z := by
  have hlim : Tendsto (fun m ↦ ∫ x in cylinderConfigurations, cutoffError m A x) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ herror
    intro m
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict cylinderConfigurations) (cutoffError m A)
  have hlim' := (weighted_density_tendsto B₁ hB₁).sub (weighted_density_tendsto B₀ hB₀)
  exact (sub_eq_zero.mp (tendsto_nhds_unique hlim' (hlim.congr hweighted))).symm

theorem cylinderStokes_of_error_tendsto (η : Extension H u v)
    (hu : IntegrableOn (density u.form) configurations) (hv : IntegrableOn (density v.form) configurations)
    (herror : Tendsto (fun m ↦ ∫ x in cylinderConfigurations, |cutoffError m η.form x|) atTop (𝓝 0)) :
    u.integral = v.integral :=
  integral_eq_of_weighted_errors hu hv (integral_error_eq_end_sub η) herror

/-- It suffices to estimate the errors on a finite cover of the configuration
space, even if the images of the charts overlap. -/
theorem error_tendsto_of_chart_errors {ι : Type*} {A : ThreeForm (ℝ × PolarChart)}
    (hi : ∀ m, IntegrableOn (fun x ↦ |cutoffError m A x|) cylinderConfigurations)
    (T : Finset ι) (D : ι → Set (Coord 19)) (hD : ∀ j ∈ T, MeasurableSet (D j))
    (hs : ∀ j ∈ T, D j ⊆ cylinderConfigurations)
    (hcover : ∀ m, ∀ᵐ x ∂volume, x ∈ cylinderConfigurations → cutoffError m A x ≠ 0 → ∃ j ∈ T, x ∈ D j)
    (herror : ∀ j ∈ T, Tendsto (fun m ↦ ∫ x in D j, |cutoffError m A x|) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x in cylinderConfigurations, |cutoffError m A x|) atTop (𝓝 0) := by
  let U := ⋃ j ∈ T, D j
  have hU : MeasurableSet U := Finset.measurableSet_biUnion T hD
  have hsub : U ⊆ cylinderConfigurations := iUnion₂_subset hs
  have hmem (x : Coord 19) : x ∈ U ↔ ∃ j ∈ T, x ∈ D j := by simp [U]
  have hlim := SectorCutoffIntegration.tendsto_abs_of_finite_cover T hU D hD
    (Eventually.of_forall fun x ↦ (hmem x).mp) (fun m j hj ↦ (hi m).mono_set (hs j hj)) herror
  apply hlim.congr
  intro m
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_cylinderConfigurations.nullMeasurableSet hsub
  filter_upwards [hcover m] with x hx
  rintro ⟨hxC, hxU⟩
  exact abs_eq_zero.mpr (by_contra fun hn ↦ hxU ((hmem x).mpr (hx hxC hn)))

theorem cylinderStokes_of_chart_errors {ι : Type*} (η : Extension H u v)
    (hu : IntegrableOn (density u.form) configurations) (hv : IntegrableOn (density v.form) configurations)
    (T : Finset ι) (D : ι → Set (Coord 19)) (hD : ∀ j ∈ T, MeasurableSet (D j))
    (hs : ∀ j ∈ T, D j ⊆ cylinderConfigurations)
    (hcover : ∀ m, ∀ᵐ x ∂volume, x ∈ cylinderConfigurations → cutoffError m η.form x ≠ 0 → ∃ j ∈ T, x ∈ D j)
    (herror : ∀ j ∈ T, Tendsto (fun m ↦ ∫ x in D j, |cutoffError m η.form x|) atTop (𝓝 0)) :
    u.integral = v.integral :=
  cylinderStokes_of_error_tendsto η hu hv
    (error_tendsto_of_chart_errors (error_integrableOn η) T D hD hs hcover herror)

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes