import Mathlib
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.DiskAsymptotics

open Set Filter MeasureTheory
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

/-- Differentiation of an integral over a fixed compact set. Joint continuity
supplies the uniform derivative bound on a compact parameter neighborhood. -/
theorem hasDerivAt_integral_compact
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [T2Space P]
    {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {K : Set P} (hK : IsCompact K) {U : Set ℝ} (hU : IsOpen U)
    {F F' : ℝ → P → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hc' : ContinuousOn (Function.uncurry F') (U ×ˢ K))
    (hd : ∀ r ∈ U, ∀ p ∈ K, HasDerivAt (fun s => F s p) (F' r p) r)
    {r₀ : ℝ} (hr₀ : r₀ ∈ U) :
    HasDerivAt (fun r => ∫ p in K, F r p ∂μ) (∫ p in K, F' r₀ p ∂μ) r₀ := by
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, Metric.closedBall r₀ ε ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hr₀)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r₀ ε).prod hK).exists_bound_of_continuousOn
    (hc'.mono (prod_mono hεU subset_rfl))
  have hs (f : ℝ → P → ℝ) (hf : ContinuousOn (Function.uncurry f) (U ×ˢ K))
      {r : ℝ} (hr : r ∈ U) : ContinuousOn (f r) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun p hp => ⟨hr, hp⟩)
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict K) (F := F) (F' := F')
    (s := Metric.closedBall r₀ ε) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds r₀ hε) ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
  · filter_upwards [hU.mem_nhds hr₀] with r hr
    exact (hs F hc hr).aestronglyMeasurable hK.measurableSet
  · exact (hs F hc hr₀).integrableOn_compact hK
  · exact (hs F' hc' hr₀).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    intro r hr
    exact hC (r, p) ⟨hr, hp⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    intro r hr
    exact hd r (hεU hr) p hp

/-- A second Peano coefficient only needs a differentiable first derivative
at the center. This is useful for integrals of smooth families. -/
theorem second_order_quotient_of_derivatives {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt f (f' r) r)
    (hf' : HasDerivAt f' c 0) (hzero : f' 0 = 0) :
    Tendsto (fun r => (f r - f 0) / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (c / 2)) := by
  have hd : Tendsto (fun r => f' r / (2 * r)) (𝓝[>] (0 : ℝ)) (𝓝 (c / 2)) := by
    have hh := hf'.tendsto_slope_zero_right.div_const 2
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev,
      mul_assoc, mul_left_comm, mul_comm] using hh
  apply HasDerivAt.lhopital_zero_nhdsGT
    (f' := f') (g' := fun r => 2 * r) ?_ ?_ ?_ ?_ ?_ hd
  · filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with r hr
    simpa using hr.sub_const (f 0)
  · exact Eventually.of_forall fun r => by
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
        using! (hasDerivAt_id r).pow 2
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (by norm_num) (ne_of_gt hr)
  · have hh := (hf.self_of_nhds).continuousAt.sub (continuousAt_const (y := f 0))
    simpa only [Pi.sub_def, sub_self] using hh.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · simpa using (tendsto_id.pow 2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 (0 ^ 2))).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- Integration commutes with the quadratic coefficient when the first
coefficient vanishes pointwise. -/
theorem integral_second_order_quotient
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [T2Space P]
    {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {K : Set P} (hK : IsCompact K) {U : Set ℝ} (hU : IsOpen U) (hU₀ : (0 : ℝ) ∈ U)
    {F F' F'' : ℝ → P → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hc' : ContinuousOn (Function.uncurry F') (U ×ˢ K))
    (hc'' : ContinuousOn (Function.uncurry F'') (U ×ˢ K))
    (hd : ∀ r ∈ U, ∀ p ∈ K, HasDerivAt (fun s => F s p) (F' r p) r)
    (hd' : ∀ r ∈ U, ∀ p ∈ K, HasDerivAt (fun s => F' s p) (F'' r p) r)
    (hz : ∀ p ∈ K, F' 0 p = 0) :
    Tendsto (fun r => ((∫ p in K, F r p ∂μ) - ∫ p in K, F 0 p ∂μ) / r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ p in K, F'' 0 p ∂μ) / 2)) := by
  apply second_order_quotient_of_derivatives (f' := fun r => ∫ p in K, F' r p ∂μ)
  · filter_upwards [hU.mem_nhds hU₀] with r hr
    exact hasDerivAt_integral_compact hK hU hc hc' hd hr
  · exact hasDerivAt_integral_compact hK hU hc' hc'' hd' hU₀
  · apply setIntegral_eq_zero_of_forall_eq_zero hz

section SmoothFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  {μ : Measure P} [IsFiniteMeasureOnCompacts μ]

/-- The derivative in the radius variable of a family indexed by `P`. -/
noncomputable def parameterDeriv (F : ℝ × P → ℝ) (q : ℝ × P) : ℝ :=
  fderiv ℝ F q (1, 0)

lemma exists_product_contDiffOn {K : Set P} (hK : IsCompact K) {F : ℝ × P → ℝ}
    (hF : ∀ p ∈ K, ContDiffAt ℝ 2 F (0, p)) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ (0 : ℝ) ∈ U ∧ K ⊆ V ∧
      ContDiffOn ℝ 2 F (U ×ˢ V) := by
  let W := {q | ContDiffAt ℝ 2 F q}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun q hq =>
    (show ContDiffAt ℝ 2 F q from hq).eventually (by norm_num)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨r, p⟩ ⟨hr, hp⟩
    simp only [mem_singleton_iff] at hr
    subst r
    exact hF p hp
  obtain ⟨U, V, hU, hV, h0, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hW hsub
  refine ⟨U, V, hU, hV, h0 (by simp), hKV, ?_⟩
  intro q hq
  exact (show ContDiffAt ℝ 2 F q from hUV hq).contDiffWithinAt

lemma parameterDeriv_hasDerivAt {F : ℝ × P → ℝ} {q : ℝ × P}
    (hF : DifferentiableAt ℝ F q) :
    HasDerivAt (fun r => F (r, q.2)) (parameterDeriv F q) q.1 := by
  have hline : HasDerivAt (fun r : ℝ => (r, q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact hF.hasFDerivAt.comp_hasDerivAt q.1 hline

lemma parameterDeriv_eq_deriv {F : ℝ × P → ℝ} {q : ℝ × P}
    (hF : DifferentiableAt ℝ F q) :
    parameterDeriv F q = deriv (fun r => F (r, q.2)) q.1 :=
  (parameterDeriv_hasDerivAt hF).deriv.symm

lemma parameterDeriv_twice_eq_deriv {F : ℝ × P → ℝ} {q : ℝ × P}
    (hF : ContDiffAt ℝ 2 F q) :
    parameterDeriv (parameterDeriv F) q = deriv (deriv (fun r => F (r, q.2))) q.1 := by
  have hd : ContDiffAt ℝ 1 (parameterDeriv F) q :=
    (hF.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  rw [parameterDeriv_eq_deriv (hd.differentiableAt (by norm_num))]
  apply Filter.EventuallyEq.deriv_eq
  have hline : Tendsto (fun r : ℝ => (r, q.2)) (𝓝 q.1) (𝓝 q) := by
    simpa only [ContinuousAt, id_eq, Prod.mk.eta] using
      (continuous_id.prodMk continuous_const).continuousAt (x := q.1)
  filter_upwards [hline.eventually (hF.eventually (by norm_num))] with r hr
  exact parameterDeriv_eq_deriv (hr.differentiableAt (by norm_num))

theorem hasDerivAt_integral_smooth_family {K : Set P} (hK : IsCompact K)
    {F : ℝ × P → ℝ} (hF : ∀ p ∈ K, ContDiffAt ℝ 2 F (0, p)) :
    HasDerivAt (fun r => ∫ p in K, F (r, p) ∂μ)
      (∫ p in K, parameterDeriv F (0, p) ∂μ) 0 := by
  obtain ⟨U, V, hU, hV, hU₀, hKV, hs⟩ := exists_product_contDiffOn hK hF
  have hs' : ContDiffOn ℝ 1 (parameterDeriv F) (U ×ˢ V) :=
    (hs.fderiv_of_isOpen (hU.prod hV) (by norm_num)).clm_apply contDiffOn_const
  apply hasDerivAt_integral_compact hK hU
    (F := fun r p => F (r, p)) (F' := fun r p => parameterDeriv F (r, p))
    (hs.continuousOn.mono (prod_mono subset_rfl hKV))
    (hs'.continuousOn.mono (prod_mono subset_rfl hKV)) ?_ hU₀
  intro r hr p hp
  exact parameterDeriv_hasDerivAt (q := (r, p))
    ((hs.contDiffAt ((hU.prod hV).mem_nhds ⟨hr, hKV hp⟩)).differentiableAt
    (by norm_num))

theorem integral_second_order_smooth_family {K : Set P} (hK : IsCompact K)
    {F : ℝ × P → ℝ} (hF : ∀ p ∈ K, ContDiffAt ℝ 2 F (0, p))
    (hz : ∀ p ∈ K, parameterDeriv F (0, p) = 0) :
    Tendsto (fun r => ((∫ p in K, F (r, p) ∂μ) - ∫ p in K, F (0, p) ∂μ) / r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ p in K, parameterDeriv (parameterDeriv F) (0, p) ∂μ) / 2)) := by
  obtain ⟨U, V, hU, hV, hU₀, hKV, hs⟩ := exists_product_contDiffOn hK hF
  have hs' : ContDiffOn ℝ 1 (parameterDeriv F) (U ×ˢ V) :=
    (hs.fderiv_of_isOpen (hU.prod hV) (by norm_num)).clm_apply contDiffOn_const
  have hs'' : ContDiffOn ℝ 0 (parameterDeriv (parameterDeriv F)) (U ×ˢ V) :=
    (hs'.fderiv_of_isOpen (hU.prod hV) (by norm_num)).clm_apply contDiffOn_const
  apply integral_second_order_quotient hK hU hU₀
    (F := fun r p => F (r, p)) (F' := fun r p => parameterDeriv F (r, p))
    (F'' := fun r p => parameterDeriv (parameterDeriv F) (r, p))
    (hs.continuousOn.mono (prod_mono subset_rfl hKV))
    (hs'.continuousOn.mono (prod_mono subset_rfl hKV))
    (hs''.continuousOn.mono (prod_mono subset_rfl hKV)) ?_ ?_ hz
  · intro r hr p hp
    exact parameterDeriv_hasDerivAt (q := (r, p))
      ((hs.contDiffAt ((hU.prod hV).mem_nhds ⟨hr, hKV hp⟩)).differentiableAt (by norm_num))
  · intro r hr p hp
    exact parameterDeriv_hasDerivAt (q := (r, p))
      ((hs'.contDiffAt ((hU.prod hV).mem_nhds ⟨hr, hKV hp⟩)).differentiableAt (by norm_num))

end SmoothFamily

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
