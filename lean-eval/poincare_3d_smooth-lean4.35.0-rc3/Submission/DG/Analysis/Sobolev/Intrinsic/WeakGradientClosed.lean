-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientUnique.lean, DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientLimit.lean, DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientClosed.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Intrinsic.WeakChartTest
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Submission.DG.Analysis.FiniteDimensional.Coercivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Submission.DG.Analysis.Integration.L2Convergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientUnique.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


theorem HasWeakRiemannianGradLp.ae_eq [CompactSpace M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G G' : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G) (hG' : HasWeakRiemannianGradLp g u G')
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 1
      (riemannianVolumeMeasure I M g))
    (hG'n : MemLp (fun x => Real.sqrt (g.inner x (G' x) (G' x))) 1
      (riemannianVolumeMeasure I M g)) :
    G =ᵐ[riemannianVolumeMeasure I M g] G' := by
  classical
  let S := chartAtlasPOUFinset (I := I) (M := M)
  let X (α : S) (i : Fin (Module.finrank ℝ E)) :=
    weightedChartTest g α i (chartAtlasPOU I M α)
      (chartAtlasPOU I M α).contMDiff (chartAtlasPOU_isSubordinate I M α)
  have hpair (α : S) (i : Fin (Module.finrank ℝ E)) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        g.inner x (G x) (X α i x) - g.inner x (G' x) (X α i x) = 0 :=
    hG.pairing_diff_smooth_aeEq_zero hG' hGn hG'n (X α i)
  have hall : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      ∀ (α : S) (i : Fin (Module.finrank ℝ E)),
        g.inner x (G x) (X α i x) - g.inner x (G' x) (X α i x) = 0 :=
    ae_all_iff.2 (fun α => ae_all_iff.2 (hpair α))
  filter_upwards [hall] with x hx
  obtain ⟨α, hαpos⟩ := (chartAtlasPOU I M).exists_pos_of_mem (mem_univ x)
  have hαS : α ∈ S := chartAtlasPOU_finset_mem.mpr ⟨x, hαpos.ne'⟩
  have hxsource : x ∈ (chartAt H α).source :=
    chartAtlasPOU_isSubordinate I M α (subset_tsupport _ hαpos.ne')
  have hxB : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxsource
  have hcoeff (i : Fin (Module.finrank ℝ E)) :
      g.inner x (G x) (chartBasisVecFiber (I := I) α i x) =
        g.inner x (G' x) (chartBasisVecFiber (I := I) α i x) := by
    have hi := hx ⟨α, hαS⟩ i
    dsimp only [X] at hi
    rw [weightedChartTest_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_sub] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left
      (div_ne_zero hαpos.ne' (chartDensity_pos g α hxB).ne'))
  have hlin : (g.inner x (G x)).toLinearMap = (g.inner x (G' x)).toLinearMap := by
    apply (chartBasisFamily (I := I) α hxB).ext
    intro i
    simpa only [ContinuousLinearMap.coe_coe, chartBasisFamily_apply] using hcoeff i
  have heval := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (G x - G' x)) hlin
  have hzero : g.inner x (G x - G' x) (G x - G' x) = 0 := by
    rw [map_sub (g.inner x), sub_apply]
    exact sub_eq_zero.mpr heval
  by_contra hne
  have hpos := g.pos x (G x - G' x) (sub_ne_zero.mpr hne)
  linarith

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientUnique.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientLimit.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma norm_le_mul_sqrt_inner (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : TangentSpace I x,
      ‖v‖ ≤ C * Real.sqrt (g.inner x v v) := by
  obtain ⟨c, hc, hbound⟩ := (g.inner x).isCoercive_of_posDef (g.pos x)
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.mpr hsqrt, fun v => ?_⟩
  have hquad : c * ‖v‖ ^ 2 ≤ g.inner x v v := by
    simpa only [pow_two, mul_assoc] using hbound v
  have h := Real.sqrt_le_sqrt hquad
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq_eq_abs, abs_norm] at h
  calc
    ‖v‖ ≤ Real.sqrt (g.inner x v v) / Real.sqrt c :=
      (le_div_iff₀ hsqrt).2 (by simpa only [mul_comm] using h)
    _ = (Real.sqrt c)⁻¹ * Real.sqrt (g.inner x v v) := by ring


theorem exists_ae_tendsto_of_summable_metric_steps [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (V : ℕ → ∀ x : M, TangentSpace I x)
    (hsum : (∑' n, eLpNorm (fun x => Real.sqrt
      (g.inner x (V (n + 1) x - V n x) (V (n + 1) x - V n x))) 2
      (riemannianVolumeMeasure I M g)) ≠ ⊤) :
    ∃ G : ∀ x : M, TangentSpace I x,
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => V n x) atTop (𝓝 (G x)) := by
  have hseries := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hsum
  have hpoint : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      ∃ v : TangentSpace I x, Tendsto (fun n => V n x) atTop (𝓝 v) := by
    filter_upwards [hseries] with x hx
    have hx' : Summable (fun n => Real.sqrt
        (g.inner x (V (n + 1) x - V n x) (V (n + 1) x - V n x))) := by
      simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hx
    obtain ⟨C, hC, hbound⟩ := norm_le_mul_sqrt_inner g x
    have hnorm : Summable (fun n => dist (V n x) (V (n + 1) x)) :=
      Summable.of_nonneg_of_le (fun _ => dist_nonneg)
        (fun n => by simpa only [dist_eq_norm, norm_sub_rev] using hbound (V (n + 1) x - V n x))
        (hx'.mul_left C)
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hnorm)
  classical
  let G : ∀ x : M, TangentSpace I x := fun x =>
    if hx : ∃ v : TangentSpace I x, Tendsto (fun n => V n x) atTop (𝓝 v) then hx.choose else 0
  refine ⟨G, ?_⟩
  filter_upwards [hpoint] with x hx
  simpa only [G, dite_eq_left hx] using hx.choose_spec


theorem eLpNorm_metric_sub_limit_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {V : ℕ → ∀ x : M, TangentSpace I x}
    {G W : ∀ x : M, TangentSpace I x}
    (hV : ∀ n, AEStronglyMeasurable (fun x => Real.sqrt
      (g.inner x (W x - V n x) (W x - V n x))) (riemannianVolumeMeasure I M g))
    (hlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => V n x) atTop (𝓝 (G x)))
    {C : ℝ≥0∞} (hbound : ∀ᶠ n in atTop, eLpNorm (fun x => Real.sqrt
      (g.inner x (W x - V n x) (W x - V n x))) 2 (riemannianVolumeMeasure I M g) ≤ C) :
    eLpNorm (fun x => Real.sqrt (g.inner x (W x - G x) (W x - G x))) 2
      (riemannianVolumeMeasure I M g) ≤ C := by
  have h_tendsto : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => Real.sqrt (g.inner x (W x - V n x) (W x - V n x))) atTop
        (𝓝 (Real.sqrt (g.inner x (W x - G x) (W x - G x)))) := by
    filter_upwards [hlim] with x hx
    have hcont : Continuous (fun v : TangentSpace I x =>
        Real.sqrt (g.inner x (W x - v) (W x - v))) :=
      Real.continuous_sqrt.comp
        (((g.inner x).continuous.comp (continuous_const.sub continuous_id)).clm_apply
          (continuous_const.sub continuous_id))
    exact (hcont.tendsto _).comp hx
  have hG : AEStronglyMeasurable
      (fun x => Real.sqrt (g.inner x (W x - G x) (W x - G x)))
      (riemannianVolumeMeasure I M g) :=
    aestronglyMeasurable_of_tendsto_ae atTop hV h_tendsto
  exact Lp.eLpNorm_le_of_ae_tendsto hbound hV hG h_tendsto


theorem exists_metricL2_limit_of_summable_steps [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (V : ℕ → ∀ x : M, TangentSpace I x)
    (hV : ∀ n m, AEStronglyMeasurable (fun x => Real.sqrt
      (g.inner x (V n x - V m x) (V n x - V m x))) (riemannianVolumeMeasure I M g))
    (hsum : (∑' n, eLpNorm (fun x => Real.sqrt
      (g.inner x (V (n + 1) x - V n x) (V (n + 1) x - V n x))) 2
      (riemannianVolumeMeasure I M g)) ≠ ⊤)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n, ∀ᶠ m in atTop, eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - V m x) (V n x - V m x))) 2
      (riemannianVolumeMeasure I M g) ≤ r n) :
    ∃ G : ∀ x : M, TangentSpace I x,
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => V n x) atTop (𝓝 (G x))) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt
        (g.inner x (V n x - G x) (V n x - G x))) 2 (riemannianVolumeMeasure I M g))
        atTop (𝓝 0) := by
  obtain ⟨G, hlim⟩ := exists_ae_tendsto_of_summable_metric_steps g V hsum
  refine ⟨G, hlim, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le)
  intro n
  exact eLpNorm_metric_sub_limit_le g (hV n) hlim (hbound n)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientLimit.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientClosed.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma abs_sqrt_inner_sub_le (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    |Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w)| ≤
      Real.sqrt (g.inner x (v - w) (v - w)) := by
  have hsym : Real.sqrt (g.inner x (w - v) (w - v)) =
      Real.sqrt (g.inner x (v - w) (v - w)) := by
    have heq : w - v = (-1 : ℝ) • (v - w) := by simp
    rw [heq, Geometry.Riemannian.sqrt_inner_smul]
    norm_num
  have hv := Geometry.Riemannian.sqrt_inner_add_le g x (v - w) w
  have hw := Geometry.Riemannian.sqrt_inner_add_le g x (w - v) v
  rw [sub_add_cancel] at hv hw
  rw [hsym] at hw
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [CompactSpace M] [T2Space M]


theorem tendsto_eLpNorm_metric_norm_sub_of_metricL2_tendsto
    (g : SmoothRiemannianMetric I M) {V : ℕ → ∀ x : M, TangentSpace I x}
    {G : ∀ x : M, TangentSpace I x}
    (hV : ∀ n, AEStronglyMeasurable (fun x => Real.sqrt
      (g.inner x (V n x) (V n x))) (riemannianVolumeMeasure I M g))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - G x) (V n x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x (V n x) (V n x)) -
      Real.sqrt (g.inner x (G x) (G x))) 2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  have hmeasure : TendstoInMeasure (riemannianVolumeMeasure I M g)
      (fun n x => Real.sqrt (g.inner x (V n x - G x) (V n x - G x))) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
    simpa only [sub_zero] using hmetric
  obtain ⟨s, _, hpoint⟩ := hmeasure.exists_seq_tendsto_ae
  have hG : AEStronglyMeasurable
      (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => hV (s n))
    filter_upwards [hpoint] with x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
      (fun _ => dist_nonneg)
    intro n
    simpa only [Real.dist_eq] using abs_sqrt_inner_sub_le g x (V (s n) x) (G x)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmetric (fun _ => bot_le)
  intro n
  have hdiffmeas : AEStronglyMeasurable
      (fun x => Real.sqrt (g.inner x (V n x) (V n x)) -
        Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g) :=
    (hV n).sub hG
  apply eLpNorm_mono_ae hdiffmeas
  filter_upwards with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
    abs_sqrt_inner_sub_le g x (V n x) (G x)


theorem memLp_metric_norm_of_smooth_limit (g : SmoothRiemannianMetric I M)
    (V : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {G : ∀ x : M, TangentSpace I x}
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - G x) (V n x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hV (n : ℕ) : Continuous (fun x => Real.sqrt (g.inner x (V n x) (V n x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g (V n) (V n))
  apply Lp.memLp_of_cauchy_tendsto (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun n => (hV n).memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact) _
  exact tendsto_eLpNorm_metric_norm_sub_of_metricL2_tendsto g
    (fun n => (hV n).aestronglyMeasurable) hmetric


theorem HasWeakRiemannianGradLp.of_metricL2_limit [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {f : ℕ → M → ℝ} {u : M → ℝ}
    (V : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {G : ∀ x : M, TangentSpace I x}
    (hf : ∀ n, MemLp (f n) 2 (riemannianVolumeMeasure I M g))
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hweak : ∀ n, HasWeakRiemannianGradLp g (f n) (fun x => V n x))
    (hpoint : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => V n x) atTop (𝓝 (G x)))
    (hscalar : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - G x) (V n x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    HasWeakRiemannianGradLp g u G := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hpair (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      AEStronglyMeasurable (fun x => g.inner x (G x) (X x)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hweak n).1 X)
    filter_upwards [hpoint] with x hx
    exact (((g.inner x).continuous.clm_apply continuous_const).tendsto (G x)).comp hx
  refine ⟨hpair, fun X hX => ?_⟩
  have hXcont : Continuous (fun x => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hXcont.continuousOn
  have hpair2 : Tendsto (fun n => eLpNorm
      (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) 2 μ) atTop (𝓝 0) := by
    have hboundlim : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (fun x => Real.sqrt
        (g.inner x (V n x - G x) (V n x - G x))) 2 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hmetric (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundlim
      (fun _ => bot_le)
    intro n
    have htarget : AEStronglyMeasurable
        (fun x => g.inner x (V n x) (X x) - g.inner x (G x) (X x)) μ :=
      ((hweak n).1 X).sub (hpair X)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul htarget
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have heq : g.inner x (V n x) (X x) - g.inner x (G x) (X x) =
        g.inner x (V n x - G x) (X x) := by rw [map_sub, sub_apply]
    rw [heq]
    calc
      |g.inner x (V n x - G x) (X x)| ≤
          Real.sqrt (g.inner x (V n x - G x) (V n x - G x)) *
            Real.sqrt (g.inner x (X x) (X x)) :=
        EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (V n x - G x) (X x)
      _ ≤ Real.sqrt (g.inner x (V n x - G x) (V n x - G x)) * C := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hC x (mem_univ x)
      _ = C * Real.sqrt (g.inner x (V n x - G x) (V n x - G x)) := mul_comm _ _
  have hpair1 := Integration.tendsto_eLpNorm_one_of_two
    (fun n => ((hweak n).1 X).sub (hpair X)) hpair2
  have hleft : Tendsto (fun n => ∫ x, g.inner x (V n x) (X x) ∂μ) atTop
      (𝓝 (∫ x, g.inner x (G x) (X x) ∂μ)) :=
    tendsto_integral_of_L1' _ (Eventually.of_forall fun n =>
      (TangentBundle.continuous_g_inner_of_smooth_sections g (V n) X).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact) hpair1
  have hdiv : MemLp (divergenceG g X) 2 μ :=
    (divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hright := (Integration.tendsto_integral_mul_of_eLpNorm_two hf hu hdiv hscalar).neg
  have heq : (fun n => ∫ x, g.inner x (V n x) (X x) ∂μ) =
      (fun n => -(∫ x, f n x * divergenceG g X x ∂μ)) :=
    funext fun n => (hweak n).pairing_eq X hX
  rw [← heq] at hright
  exact tendsto_nhds_unique hleft hright


theorem tendsto_integral_metric_energy_of_smooth_limit (g : SmoothRiemannianMetric I M)
    (V : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {G : ∀ x : M, TangentSpace I x}
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - G x) (V n x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g.inner x (V n x) (V n x) ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 (∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hV (n : ℕ) : MemLp (fun x => Real.sqrt (g.inner x (V n x) (V n x))) 2 μ :=
    (Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g (V n) (V n))).memLp_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hG := memLp_metric_norm_of_smooth_limit g V hmetric
  have hnorm := tendsto_eLpNorm_metric_norm_sub_of_metricL2_tendsto g
    (fun n => (hV n).aestronglyMeasurable) hmetric
  have hnonneg (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  simpa only [Real.sq_sqrt (hnonneg _ _)] using
    Integration.tendsto_integral_sq_of_eLpNorm_two hV hG hnorm

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakGradientClosed.lean ======
