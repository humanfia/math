import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.Global
import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.Euclidean
import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.Coercivity
import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.ChartMeasure

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality

variable {X J E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- On a small chart neighborhood, local Poincare and uniform positivity control
squared deviations by the global energy. -/
lemma chart_local_control {d : ℕ} [NeZero d] (e : E ≃L[ℝ] (Fin d → ℝ))
    (φ : OpenPartialHomeomorph X E) {x₀ : X} (hx₀ : x₀ ∈ φ.source)
    {ρ : E → ℝ} (hρ : ContinuousOn ρ φ.target) (hρpos : ∀ y ∈ φ.target, 0 < ρ y)
    (hmap : (μ.restrict φ.source).map φ =
      (Measure.addHaar.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hQ : ContinuousOn Q φ.target)
    (hQpos : ∀ y ∈ φ.target, ∀ l : E →L[ℝ] ℝ, l ≠ 0 → 0 < l (Q y l))
    {u P : J → X → ℝ} (hu : ∀ j, Continuous (u j)) (hP : ∀ j, Continuous (P j))
    (hPpos : ∀ j x, 0 ≤ P j x)
    (hsmooth : ∀ j, ContDiffOn ℝ 1 (fun y => u j (φ.symm y)) φ.target)
    (hformula : ∀ j x, x ∈ φ.source → P j x =
      fderiv ℝ (fun y => u j (φ.symm y)) (φ x)
        (Q (φ x) (fderiv ℝ (fun y => u j (φ.symm y)) (φ x)))) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ center : J → ℝ,
      CenterControl μ u (fun j => ∫ x, P j x ∂μ) center U := by
  classical
  obtain ⟨V, K, hV, hzV, hVK, hK, hKT, C, hC, hlocal⟩ :=
    model_local_poincare e φ.open_target (φ.map_source hx₀)
  have hVT := hVK.trans hKT
  obtain ⟨m, hm, hlower⟩ := hK.exists_forall_le' (hρ.mono hKT)
    (a := (0 : ℝ)) (fun y hy => hρpos y (hKT hy))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hρ.mono hKT)
  let R := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hupper : ∀ y ∈ K, ρ y ≤ R := by
    intro y hy
    calc
      ρ y ≤ ‖ρ y‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (ρ y)
      _ ≤ B := hB y hy
      _ ≤ R := le_max_left _ _
  obtain ⟨A, hA, hcoerc⟩ := compact_dual_coercivity hK (hQ.mono hKT)
    (fun y hy => hQpos y (hKT hy))
  let f : J → E → ℝ := fun j y => u j (φ.symm y)
  choose a ha using fun j => hlocal (f j) (hsmooth j)
  let U := φ.source ∩ φ ⁻¹' V
  refine ⟨U, φ.isOpen_inter_preimage hV, ⟨hx₀, hzV⟩, a,
    R * C * (A / m), by positivity, fun j => ?_⟩
  have hf : ContinuousOn (f j) φ.target := (hsmooth j).continuousOn
  have hp : ContinuousOn (fun y => P j (φ.symm y)) φ.target :=
    (hP j).comp_continuousOn φ.continuousOn_symm
  have hi : IntegrableOn (fun y => (f j y - a j) ^ 2) V Measure.addHaar :=
    ((hf.sub continuousOn_const |>.pow 2).mono hKT |>.integrableOn_compact hK).mono_set hVK
  have hwi : IntegrableOn (fun y => ρ y * (f j y - a j) ^ 2) V Measure.addHaar :=
    ((hρ.mul (hf.sub continuousOn_const |>.pow 2)).mono hKT
      |>.integrableOn_compact hK).mono_set hVK
  have hpi : IntegrableOn (fun y => ρ y * P j (φ.symm y)) V Measure.addHaar :=
    ((hρ.mul hp).mono hKT |>.integrableOn_compact hK).mono_set hVK
  have hdi : IntegrableOn (fun y => ‖fderiv ℝ (f j) y‖ ^ 2) V Measure.addHaar :=
    (((hsmooth j).continuousOn_fderiv_of_isOpen φ.open_target le_rfl).norm.pow 2
      |>.mono hKT |>.integrableOn_compact hK).mono_set hVK
  have hweight : (∫ y in V, ρ y * (f j y - a j) ^ 2 ∂Measure.addHaar) ≤
      R * ∫ y in V, (f j y - a j) ^ 2 ∂Measure.addHaar := by
    rw [← integral_const_mul]
    apply integral_mono_ae hwi (hi.const_mul R)
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    exact mul_le_mul_of_nonneg_right (hupper y (hVK hy)) (sq_nonneg _)
  have hgrad : (∫ y in V, ‖fderiv ℝ (f j) y‖ ^ 2 ∂Measure.addHaar) ≤
      (A / m) * ∫ y in V, ρ y * P j (φ.symm y) ∂Measure.addHaar := by
    rw [← integral_const_mul]
    apply integral_mono_ae hdi (hpi.const_mul (A / m))
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    have hyT := hVT hy
    have hform : P j (φ.symm y) = (fderiv ℝ (f j) y) (Q y (fderiv ℝ (f j) y)) := by
      simpa only [φ.right_inv hyT] using hformula j (φ.symm y) (φ.map_target hyT)
    have hco : ‖fderiv ℝ (f j) y‖ ^ 2 ≤ A * P j (φ.symm y) :=
      hform ▸ hcoerc y (hVK hy) (fderiv ℝ (f j) y)
    have hlo := hlower y (hVK hy)
    have hnon := hPpos j (φ.symm y)
    have hmul : m * ‖fderiv ℝ (f j) y‖ ^ 2 ≤ A * (ρ y * P j (φ.symm y)) := by
      calc
        _ ≤ m * (A * P j (φ.symm y)) := mul_le_mul_of_nonneg_left hco hm.le
        _ ≤ A * (ρ y * P j (φ.symm y)) := by nlinarith
    have hdiv := (le_div_iff₀ hm).mpr (by simpa [mul_comm] using hmul)
    convert hdiv using 1
    ring
  have henergy : (∫ y in V, ρ y * P j (φ.symm y) ∂Measure.addHaar) ≤
      ∫ x, P j x ∂μ := by
    rw [← chart_setIntegral φ hρ hρpos hmap hV hVT (hP j).continuousOn]
    exact setIntegral_le_integral (continuous_integrable (hP j))
      (Eventually.of_forall (hPpos j))
  calc
    (∫ x in U, (u j x - a j) ^ 2 ∂μ) =
        ∫ y in V, ρ y * (f j y - a j) ^ 2 ∂Measure.addHaar :=
      chart_setIntegral φ hρ hρpos hmap hV hVT (((hu j).sub continuous_const).pow 2).continuousOn
    _ ≤ R * ∫ y in V, (f j y - a j) ^ 2 ∂Measure.addHaar := hweight
    _ ≤ R * (C * ∫ y in V, ‖fderiv ℝ (f j) y‖ ^ 2 ∂Measure.addHaar) :=
      mul_le_mul_of_nonneg_left (ha j) hR.le
    _ ≤ R * (C * ((A / m) * ∫ y in V, ρ y * P j (φ.symm y) ∂Measure.addHaar)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad hC.le) hR.le
    _ ≤ R * (C * ((A / m) * ∫ x, P j x ∂μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left henergy (by positivity)) hC.le) hR.le
    _ = _ := by ring

end Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
