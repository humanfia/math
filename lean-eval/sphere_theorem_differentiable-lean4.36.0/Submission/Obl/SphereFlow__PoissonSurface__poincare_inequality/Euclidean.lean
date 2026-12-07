import Mathlib
import Submission.Vendor.LeanPool.CaffarelliKohnNirenberg.Foundation.Sobolev.Poincare.Lp

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ContDiff NNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality

lemma pi_ball_poincare {d : ℕ} [NeZero d] (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 f →
      ∃ a : ℝ, (∫ x in ball z r, (f x - a) ^ 2) ≤
        C * ∫ x in ball z r, ‖fderiv ℝ f x‖ ^ 2 := by
  have hU : CKN.IsOpenBoundedConvexDomain (ball z r) := by
    refine ⟨isOpen_ball, ?_, convex_ball z r⟩
    obtain ⟨B, hB⟩ := (isBounded_ball : Bornology.IsBounded (ball z r)).exists_norm_le
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx i => ?_⟩
    exact (le_trans (by simpa using norm_le_pi_norm x i) (hB x hx)).trans (le_max_left _ _)
  let : IsFiniteMeasure (CKN.volumeMeasureOn (ball z r)) := hU.isFiniteMeasure_restrict_volume
  let K : ℝ :=
    (volume.real (ball z r))⁻¹ * ((2 * Classical.choose hU.isBoundedDomain) ^ d / (d : ℝ))
  let L : ℝ := (d : ℝ) * volume.real (ball (0 : Fin d → ℝ) 1) *
    (4 * Classical.choose hU.isBoundedDomain)
  refine ⟨K ^ 2 * L ^ 2 + 1, by positivity, fun f hf => ⟨CKN.integralAverage (ball z r) f, ?_⟩⟩
  have hfint : IntegrableOn f (ball z r) :=
    (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hvol : 0 < volume.real (ball z r) := ENNReal.toReal_pos
    (ne_of_gt (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr))) hU.isBoundedDomain.volume_lt_top.ne
  have h := CKN.integral_rpow_norm_sub_integralAverage_le_bound_of_isOpenBoundedConvexDomain
    hU hfint hf (p := 2) (by norm_num) hvol
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  have h' : (∫ x in ball z r, (f x - CKN.integralAverage (ball z r) f) ^ 2) ≤
      (K ^ 2 * L ^ 2) * ∫ x in ball z r, ‖fderiv ℝ f x‖ ^ 2 := by
    simpa [K, L, measureReal_def, mul_assoc] using h
  have he : 0 ≤ ∫ x in ball z r, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg (fun x => sq_nonneg _)
  nlinarith

lemma contDiff_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (hO : IsOpen O) {f χ : E → ℝ}
    (hf : ContDiffOn ℝ 1 f O) (hχ : ContDiff ℝ 1 χ) (hs : tsupport χ ⊆ O) :
    ContDiff ℝ 1 (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds (hs hx)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]

/-- A ball with compact closure inside an open set has a Poincare estimate for locally smooth maps. -/
lemma pi_local_poincare {d : ℕ} [NeZero d] {O : Set (Fin d → ℝ)}
    (hO : IsOpen O) {z : Fin d → ℝ} (hz : z ∈ O) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ O ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f : (Fin d → ℝ) → ℝ, ContDiffOn ℝ 1 f O →
        ∃ a : ℝ, (∫ x in ball z r, (f x - a) ^ 2) ≤
          C * ∫ x in ball z r, ‖fderiv ℝ f x‖ ^ 2 := by
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hz)
  let χ : ContDiffBump z := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨C, hC, hineq⟩ := pi_ball_poincare z (half_pos hR)
  refine ⟨R / 2, half_pos hR, (closedBall_subset_closedBall (half_le_self hR.le)).trans hRO,
    C, hC, fun f hf => ?_⟩
  let g : (Fin d → ℝ) → ℝ := fun x => χ x * f x
  have hg : ContDiff ℝ 1 g := contDiff_cutoff hO hf χ.contDiff (by rwa [χ.tsupport_eq])
  have heq {x : Fin d → ℝ} (hx : x ∈ ball z (R / 2)) : g =ᶠ[𝓝 x] f := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx] with y hy
    simp [g, hy]
  obtain ⟨a, ha⟩ := hineq g hg
  refine ⟨a, ?_⟩
  convert ha using 1
  · apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    dsimp only
    rw [(heq hx).eq_of_nhds]
  · congr 1
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    dsimp only
    rw [(heq hx).fderiv_eq]


lemma setIntegral_linearEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (ν : Measure E) {B : Set F} (hB : MeasurableSet B) (f : E → ℝ) :
    (∫ x in e ⁻¹' B, f x ∂ν) = ∫ y in B, f (e.symm y) ∂ν.map e := by
  rw [restrict_map e.continuous.measurable hB]
  simpa using (integral_map_equiv e.toHomeomorph.toMeasurableEquiv (fun y => f (e.symm y))).symm

/-- Local Poincare for any finite-dimensional real model space, with its Haar measure. -/
lemma model_local_poincare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} [NeZero d] (e : E ≃L[ℝ] (Fin d → ℝ))
    {O : Set E} (hO : IsOpen O) {z : E} (hz : z ∈ O) :
    ∃ V K : Set E, IsOpen V ∧ z ∈ V ∧ V ⊆ K ∧ IsCompact K ∧ K ⊆ O ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, ContDiffOn ℝ 1 f O →
        ∃ a : ℝ, (∫ x in V, (f x - a) ^ 2 ∂Measure.addHaar) ≤
          C * ∫ x in V, ‖fderiv ℝ f x‖ ^ 2 ∂Measure.addHaar := by
  let O' : Set (Fin d → ℝ) := e.symm ⁻¹' O
  have hO' : IsOpen O' := hO.preimage e.symm.continuous
  obtain ⟨r, hr, hrO, C, hC, hlocal⟩ := pi_local_poincare hO' (z := e z) (by simpa [O'])
  let B := ball (e z) r
  let D := closedBall (e z) r
  let V := e ⁻¹' B
  let K := e ⁻¹' D
  let N := ‖e.symm.toContinuousLinearMap‖ ^ 2 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hK : IsCompact K := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hKO : K ⊆ O := by
    intro x hx
    have := hrO hx
    simpa [O'] using this
  refine ⟨V, K, isOpen_ball.preimage e.continuous, by simpa [V, B],
    preimage_mono ball_subset_closedBall, hK, hKO, C * N, mul_pos hC hN, fun f hf => ?_⟩
  let ν : Measure (Fin d → ℝ) := Measure.addHaar.map e
  let c : ℝ≥0 := ν.addHaarScalarFactor volume
  have hmap : ν = c • volume := isAddLeftInvariant_eq_smul _ _
  have hc : 0 < (c : ℝ) := by exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume
  have hchange (F : E → ℝ) : (∫ x in V, F x ∂Measure.addHaar) =
      (c : ℝ) * ∫ y in B, F (e.symm y) := by
    rw [setIntegral_linearEquiv e _ isOpen_ball.measurableSet F]
    change (∫ y in B, F (e.symm y) ∂ν) = _
    rw [hmap, restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  let g := f ∘ e.symm
  have hg : ContDiffOn ℝ 1 g O' := hf.comp e.symm.contDiff.contDiffOn (fun y hy => hy)
  obtain ⟨a, ha⟩ := hlocal g hg
  have hdf : ContinuousOn (fun y => fderiv ℝ f (e.symm y)) O' :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).comp e.symm.continuous.continuousOn
      (fun y hy => hy)
  have hgi : IntegrableOn (fun y => ‖fderiv ℝ g y‖ ^ 2) B :=
    ((hg.continuousOn_fderiv_of_isOpen hO' le_rfl).norm.pow 2 |>.mono hrO
      |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hfi : IntegrableOn (fun y => ‖fderiv ℝ f (e.symm y)‖ ^ 2) B :=
    (hdf.norm.pow 2 |>.mono hrO |>.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hder : (∫ y in B, ‖fderiv ℝ g y‖ ^ 2) ≤
      N * ∫ y in B, ‖fderiv ℝ f (e.symm y)‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae hgi (hfi.const_mul N)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyO : e.symm y ∈ O := hrO (ball_subset_closedBall hy)
    have hd := ((hf.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by norm_num)).hasFDerivAt
    have hchain : fderiv ℝ g y = (fderiv ℝ f (e.symm y)).comp e.symm.toContinuousLinearMap :=
      (hd.comp y e.symm.hasFDerivAt).fderiv
    rw [hchain]
    have hn := (fderiv ℝ f (e.symm y)).opNorm_comp_le e.symm.toContinuousLinearMap
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    dsimp [N]
    nlinarith [sq_nonneg ‖fderiv ℝ f (e.symm y)‖]
  refine ⟨a, ?_⟩
  rw [hchange (fun x => (f x - a) ^ 2), hchange (fun x => ‖fderiv ℝ f x‖ ^ 2)]
  calc
    _ ≤ (c : ℝ) * (C * ∫ y in B, ‖fderiv ℝ g y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ha hc.le
    _ ≤ (c : ℝ) * (C * (N * ∫ y in B, ‖fderiv ℝ f (e.symm y)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hder hC.le) hc.le
    _ = _ := by ring

end Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
