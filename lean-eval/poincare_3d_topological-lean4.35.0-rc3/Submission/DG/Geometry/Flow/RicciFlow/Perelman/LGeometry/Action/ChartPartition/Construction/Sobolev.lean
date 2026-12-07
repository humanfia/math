-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Regularity/AbsolutelyContinuous.lean, DifferentialGeometry/Geometry/Operator/Family/Gram/Sobolev.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/Sobolev.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Construction/Sobolev.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.AbsolutelyContinuous
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Basic
import Submission.DG.Analysis.Calculus.Manifold.AbsolutelyContinuous
import Submission.DG.Geometry.Operator.Family.Gram.Curve
import Submission.DG.Geometry.Operator.Family.Gram.Carrier
import Submission.DG.Geometry.Metric.ChartLipschitz
import Submission.DG.Geometry.Metric.Distance.Topology
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.Scalar
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Submission.DG.Topology.Manifold.CurveChart.Subdivision
import Submission.DG.Analysis.Parabolic.TimeSobolev.Curve.Partition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Regularity/AbsolutelyContinuous.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace Real X]
  [FiniteDimensional Real X]

namespace timeH1

theorem exists_of_absolutelyContinuousOnInterval {T : Real} (f : Real → X)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hderiv : MemLp (_root_.deriv f) 2 (timeMeasure T)) :
    ∃ u : timeH1 X T,
      EqOn u.toFun f (Icc (0 : Real) T) ∧
        u.deriv =ᵐ[timeMeasure T] _root_.deriv f := by
  let u : timeH1 X T := mk (f 0) (hderiv.toLp (_root_.deriv f))
  have huDeriv : u.deriv =ᵐ[timeMeasure T] _root_.deriv f :=
    hderiv.coeFn_toLp
  refine ⟨u, ?_, huDeriv⟩
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : Ι (0 : Real) t ⊆ Icc (0 : Real) T := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  have hae : (fun s ↦ u.deriv s) =ᵐ[volume.restrict (Ι 0 t)]
      _root_.deriv f := by
    change ∀ᵐ s ∂volume.restrict (Ι 0 t), u.deriv s = _root_.deriv f s
    exact ae_mono (Measure.restrict_mono hsub le_rfl) huDeriv
  rw [toFun_apply, show u.initial = f 0 by rfl,
    intervalIntegral.integral_congr_ae_restrict hae]
  have hft : AbsolutelyContinuousOnInterval f 0 t :=
    hf.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
  rw [hft.integral_deriv_eq_sub_vector]
  abel

end timeH1

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Regularity/AbsolutelyContinuous.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Family/Gram/Sobolev.lean ======
section


noncomputable section

open Filter Function MeasureTheory Set
open scoped Manifold ContDiff Interval Topology

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem MetricConnectionFamilyOn.exists_timeH1_extChartAt
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (p : M) {L : ℝ} (gamma : ℝ → M) (tau : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ gamma) 0 L)
    (hsrc : MapsTo gamma (uIcc 0 L) (chartAt H p).source)
    (hchart : MapsTo ((extChartAt I p) ∘ gamma) (Icc 0 L)
      (interior (extChartAt I p).target))
    (htau : ContinuousOn tau (Icc 0 L))
    (hreg : MapsTo tau (Icc 0 L) D.regular)
    (hInt : Integrable (fun r ↦ (G.metric (tau r)).inner (gamma r)
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))) (timeMeasure L)) :
    ∃ u : timeH1 E L,
      EqOn u.toFun ((extChartAt I p) ∘ gamma) (Icc 0 L) ∧
        u.deriv =ᵐ[timeMeasure L] deriv ((extChartAt I p) ∘ gamma) := by
  let f := (extChartAt I p) ∘ gamma
  have hmdiff : ∀ᵐ r ∂timeMeasure L, MDifferentiableAt 𝓘(ℝ, ℝ) I gamma r :=
    ae_mono (Measure.restrict_mono Icc_subset_uIcc le_rfl)
      (hAC.ae_mdifferentiableAt_of_extChartAt p hsrc)
  obtain ⟨c, hc, hcLower⟩ := chartGramOp_lower hG (mapsTo_iff_image_subset.mp hreg)
    (isCompact_Icc.image_of_continuousOn htau) p (mapsTo_iff_image_subset.mp hchart)
    (isCompact_Icc.image_of_continuousOn (hAC.continuousOn.mono Icc_subset_uIcc))
  have hsqBound : ∀ᵐ r ∂timeMeasure L,
      ‖deriv f r‖ ^ 2 ≤ |(G.metric (tau r)).inner (gamma r)
        ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))
        ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))| / c := by
    filter_upwards [hmdiff, ae_restrict_mem measurableSet_Icc] with r hmd hr
    apply (le_div_iff₀' hc).2
    have hgram := hcLower (tau r, f r) ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩ (deriv f r)
    dsimp only [f, Function.comp_apply] at hgram
    rw [chartGramOp_inner_deriv G p (tau r) hmd (hsrc (Icc_subset_uIcc hr))] at hgram
    exact hgram.trans (le_abs_self _)
  have hdmeas := aestronglyMeasurable_deriv f (timeMeasure L)
  have hsqInt : Integrable (fun r ↦ ‖deriv f r‖ ^ 2) (timeMeasure L) :=
    (hInt.abs.div_const c).mono_nonneg (hdmeas.norm.pow 2)
      (Eventually.of_forall fun r ↦ sq_nonneg ‖deriv f r‖) hsqBound
  exact timeH1.exists_of_absolutelyContinuousOnInterval f hAC
    ((memLp_two_iff_integrable_sq_norm hdmeas).2 hsqInt)

end DifferentialGeometry.Geometry.Curvature

end

noncomputable section

open Filter Function MeasureTheory Set
open scoped Manifold ContDiff Interval Topology

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem MetricConnectionFamilyOn.exists_timeH1_extChartAt_of_carrier
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (p : M) {L : ℝ} (gamma : ℝ → M) (tau : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ gamma) 0 L)
    (hsrc : MapsTo gamma (uIcc 0 L) (chartAt H p).source)
    (htau : ContinuousOn tau (Icc 0 L))
    (hreg : MapsTo tau (Icc 0 L) D.carrier)
    (hInt : Integrable (fun r ↦ (G.metric (tau r)).inner (gamma r)
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))) (timeMeasure L)) :
    ∃ u : timeH1 E L,
      EqOn u.toFun ((extChartAt I p) ∘ gamma) (Icc 0 L) ∧
        u.deriv =ᵐ[timeMeasure L] deriv ((extChartAt I p) ∘ gamma) := by
  let f := (extChartAt I p) ∘ gamma
  have hmdiff : ∀ᵐ r ∂timeMeasure L, MDifferentiableAt 𝓘(ℝ, ℝ) I gamma r :=
    ae_mono (Measure.restrict_mono Icc_subset_uIcc le_rfl)
      (hAC.ae_mdifferentiableAt_of_extChartAt p hsrc)
  have hchart : MapsTo ((extChartAt I p) ∘ gamma) (Icc 0 L) (extChartAt I p).target := by
    intro r hr
    exact (extChartAt I p).map_source (by
      simpa only [extChartAt_source] using hsrc (Icc_subset_uIcc hr))
  obtain ⟨c, hc, hcLower⟩ := chartGramOp_lower_of_carrier hG (mapsTo_iff_image_subset.mp hreg)
    (isCompact_Icc.image_of_continuousOn htau) p (mapsTo_iff_image_subset.mp hchart)
    (isCompact_Icc.image_of_continuousOn (hAC.continuousOn.mono Icc_subset_uIcc))
  have hsqBound : ∀ᵐ r ∂timeMeasure L,
      ‖deriv f r‖ ^ 2 ≤ |(G.metric (tau r)).inner (gamma r)
        ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))
        ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))| / c := by
    filter_upwards [hmdiff, ae_restrict_mem measurableSet_Icc] with r hmd hr
    apply (le_div_iff₀' hc).2
    have hgram := hcLower (tau r, f r) ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩ (deriv f r)
    dsimp only [f, Function.comp_apply] at hgram
    rw [chartGramOp_inner_deriv G p (tau r) hmd (hsrc (Icc_subset_uIcc hr))] at hgram
    exact hgram.trans (le_abs_self _)
  have hdmeas := aestronglyMeasurable_deriv f (timeMeasure L)
  have hsqInt : Integrable (fun r ↦ ‖deriv f r‖ ^ 2) (timeMeasure L) :=
    (hInt.abs.div_const c).mono_nonneg (hdmeas.norm.pow 2)
      (Eventually.of_forall fun r ↦ sq_nonneg ‖deriv f r‖) hsqBound
  exact timeH1.exists_of_absolutelyContinuousOnInterval f hAC
    ((memLp_two_iff_integrable_sq_norm hdmeas).2 hsqInt)

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Family/Gram/Sobolev.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/Sobolev.lean ======
section


noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Interval Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M] [PreconnectedSpace M] {D : RealTimeInterval}

theorem exists_timeH1_extChartAt_of_intervalIntegrable_lRegularizedLagrangian
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T A B : ℝ) (hAB : A ≤ B) (alpha : ℝ → M) (p : M)
    (hAC : let _ : PseudoMetricSpace M := (S.base.metric T).toPseudoMetricSpace;
      AbsolutelyContinuousOnInterval alpha A B)
    (hsrc : MapsTo alpha (Icc A B) (chartAt H p).source)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume A B)
    (hreg : ∀ s ∈ Icc A B, T - s ^ 2 ∈ D.regular) :
    ∃ u : timeH1 E (B - A),
      EqOn u.toFun (fun r ↦ extChartAt I p (alpha (A + r))) (Icc 0 (B - A)) ∧
        u.deriv =ᵐ[timeMeasure (B - A)]
          deriv (fun r ↦ extChartAt I p (alpha (A + r))) := by
  let _ : PseudoMetricSpace M := (S.base.metric T).toPseudoMetricSpace
  let L : ℝ := B - A
  let beta : ℝ → M := fun r ↦ alpha (A + r)
  let tau : ℝ → ℝ := fun r ↦ T - (A + r) ^ 2
  have hL : 0 ≤ L := sub_nonneg.mpr hAB
  have hαc : ContinuousOn alpha (uIcc A B) :=
    (uniformContinuousOn_of_absolutelyContinuousOnInterval hAC).continuousOn
  have hmaps : MapsTo (fun r : ℝ ↦ A + r) (Icc 0 L) (Icc A B) := by
    intro r hr
    exact ⟨le_add_of_nonneg_right hr.1, by dsimp only [L] at hr; linarith [hr.2]⟩
  have hfAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ beta) 0 L := by
    let cg : ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
      (S.base.metric T).toContinuousRiemannianMetric
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
    let _ : IsRiemannianManifold I M := ⟨fun _ _ ↦ rfl⟩
    have hshiftAC : AbsolutelyContinuousOnInterval beta 0 L :=
      hAC.comp_monotone_lipschitzOn (isometry_add_left A).lipschitzWith.lipschitzOnWith
        (by intro x _ y _ hxy; linarith)
        (by simpa only [uIcc_of_le hL, uIcc_of_le hAB] using hmaps)
    obtain ⟨C, hchart⟩ :=
      Geometry.Riemannian.exists_lipschitzOnWith_extChartAt_of_isCompact (I := I) p
        (isCompact_Icc.image_of_continuousOn (hαc.mono Icc_subset_uIcc))
        (by simpa only [extChartAt_source] using mapsTo_iff_image_subset.mp hsrc)
    exact hchart.comp_absolutelyContinuousOnInterval (fun r hr ↦
      ⟨A + r, hmaps (by simpa only [uIcc_of_le hL] using hr), rfl⟩) hshiftAC
  have hsrcShift : MapsTo beta (uIcc 0 L) (chartAt H p).source := by
    simpa only [uIcc_of_le hL, beta, Function.comp_def] using hsrc.comp hmaps
  have hchart : MapsTo ((extChartAt I p) ∘ beta) (Icc 0 L)
      (interior (extChartAt I p).target) := by
    intro r hr
    rw [(isOpen_extChartAt_target (I := I) p).interior_eq]
    exact (extChartAt I p).map_source (by
      simpa only [extChartAt_source] using hsrcShift (Icc_subset_uIcc hr))
  have hmdiff : ∀ᵐ r ∂timeMeasure L,
      MDifferentiableAt 𝓘(ℝ, ℝ) I alpha (A + r) := by
    have hshift := hfAC.ae_mdifferentiableAt_of_extChartAt p hsrcShift
    rw [uIcc_of_le hL] at hshift
    filter_upwards [hshift] with r hr
    have hsub : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun s : ℝ ↦ s - A) (A + r) :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((hasDerivAt_id (A + r)).sub_const A).differentiableAt
    have hcomp := MDifferentiableAt.comp_of_eq (x := A + r) (f := fun s : ℝ ↦ s - A)
      hr hsub (show A + r - A = r by ring)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards with s
    simp only [Function.comp_apply, beta]
    congr 1
    ring
  have hcarrier : ∀ s ∈ uIcc A B, T - s ^ 2 ∈ D.carrier := by
    intro s hs
    exact D.regular_subset (hreg s (by simpa only [uIcc_of_le hAB] using hs))
  have hEnergy : IntervalIntegrable
      (fun s ↦ (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) volume A B := by
    convert (hLag.sub (lScalar_int S hSc T A B alpha hcarrier hαc)).const_mul 2 using 1
    funext s
    dsimp only [lRegularizedLagrangian]
    ring
  have hEnergyShift : IntervalIntegrable
      (fun r ↦ (S.base.metric (tau r)).inner (beta r)
        (lVelocity (I := I) alpha (A + r)) (lVelocity (I := I) alpha (A + r)))
        volume 0 L := by
    simpa only [L, sub_self] using
      (IntervalIntegrable.comp_add_left_iff (a := A) (b := B) (c := A)).2 hEnergy
  have hInt : Integrable (fun r ↦ (S.family.metric (tau r)).inner (beta r)
      ((mfderiv 𝓘(ℝ, ℝ) I beta r : ℝ →L[ℝ] _) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I beta r : ℝ →L[ℝ] _) (1 : ℝ))) (timeMeasure L) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL] at hEnergyShift
    apply hEnergyShift.congr
    filter_upwards [hmdiff] with r hr
    have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ A + s) r :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((hasDerivAt_id r).const_add A).differentiableAt
    have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ A + s) r) (1 : ℝ) = 1 := by
      rw [mfderiv_eq_fderiv]
      exact ((hasDerivAt_id r).const_add A).deriv
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
      (I'' := I) r hr hadd (1 : ℝ)
    rw [hd] at hcomp
    change (S.family.metric (tau r)).inner (beta r)
      ((mfderiv 𝓘(ℝ, ℝ) I alpha (A + r)) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I alpha (A + r)) (1 : ℝ)) = _
    rw [show (mfderiv 𝓘(ℝ, ℝ) I beta r) (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) I alpha (A + r)) (1 : ℝ) from hcomp]
  exact MetricConnectionFamilyOn.exists_timeH1_extChartAt S.family hMet p beta tau hfAC hsrcShift
    hchart (continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2))
    (fun r hr ↦ hreg _ (hmaps hr)) hInt

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Interval Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem exists_timeH1_extChartAt_of_absolutelyContinuousOnInterval
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T A B : ℝ) (hAB : A ≤ B) (alpha : ℝ → M) (p : M)
    (hAC : Manifold.absolutelyContinuousOnInterval I alpha A B)
    (hsrc : MapsTo alpha (Icc A B) (chartAt H p).source)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume A B)
    (hreg : ∀ s ∈ Icc A B, T - s ^ 2 ∈ D.carrier) :
    ∃ u : timeH1 E (B - A),
      EqOn u.toFun (fun r ↦ extChartAt I p (alpha (A + r))) (Icc 0 (B - A)) ∧
        u.deriv =ᵐ[timeMeasure (B - A)]
          deriv (fun r ↦ extChartAt I p (alpha (A + r))) := by
  let L : ℝ := B - A
  let beta : ℝ → M := fun r ↦ alpha (A + r)
  let tau : ℝ → ℝ := fun r ↦ T - (A + r) ^ 2
  have hL : 0 ≤ L := sub_nonneg.mpr hAB
  have hαc : ContinuousOn alpha (uIcc A B) :=
    hAC.1
  have hmaps : MapsTo (fun r : ℝ ↦ A + r) (Icc 0 L) (Icc A B) := by
    intro r hr
    exact ⟨le_add_of_nonneg_right hr.1, by dsimp only [L] at hr; linarith [hr.2]⟩
  have hfAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ beta) 0 L := by
    have hcoord : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ alpha) A B :=
      hAC.2 p A B Subset.rfl (by simpa only [uIcc_of_le hAB] using hsrc)
    exact hcoord.comp_monotone_lipschitzOn (isometry_add_left A).lipschitzWith.lipschitzOnWith
      (by intro x _ y _ hxy; linarith)
      (by simpa only [uIcc_of_le hL, uIcc_of_le hAB] using hmaps)
  have hsrcShift : MapsTo beta (uIcc 0 L) (chartAt H p).source := by
    simpa only [uIcc_of_le hL, beta, Function.comp_def] using hsrc.comp hmaps
  have hmdiff : ∀ᵐ r ∂timeMeasure L,
      MDifferentiableAt 𝓘(ℝ, ℝ) I alpha (A + r) := by
    have hshift := hfAC.ae_mdifferentiableAt_of_extChartAt p hsrcShift
    rw [uIcc_of_le hL] at hshift
    filter_upwards [hshift] with r hr
    have hsub : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun s : ℝ ↦ s - A) (A + r) :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((hasDerivAt_id (A + r)).sub_const A).differentiableAt
    have hcomp := MDifferentiableAt.comp_of_eq (x := A + r) (f := fun s : ℝ ↦ s - A)
      hr hsub (show A + r - A = r by ring)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards with s
    simp only [Function.comp_apply, beta]
    congr 1
    ring
  have hcarrier : ∀ s ∈ uIcc A B, T - s ^ 2 ∈ D.carrier := by
    intro s hs
    exact hreg s (by simpa only [uIcc_of_le hAB] using hs)
  have hScalar : IntervalIntegrable
      (fun s ↦ 2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s)) volume A B := by
    have hpair : ContinuousOn (fun s : ℝ ↦ (T - s ^ 2, alpha s)) (uIcc A B) :=
      (continuous_const.sub (continuous_id.pow 2)).continuousOn.prodMk hαc
    have hmapsScalar : MapsTo (fun s : ℝ ↦ (T - s ^ 2, alpha s))
        (uIcc A B) (D.carrier ×ˢ (univ : Set M)) :=
      fun s hs ↦ ⟨hcarrier s hs, mem_univ _⟩
    have hscalar : ContinuousOn (fun s : ℝ ↦ S.scalar (T - s ^ 2) (alpha s)) (uIcc A B) := by
      simpa only [Function.comp_def] using hSc.scalar_continuousOn.comp hpair hmapsScalar
    exact (((continuous_const.mul (continuous_id.pow 2)).continuousOn).mul hscalar).intervalIntegrable
  have hEnergy : IntervalIntegrable
      (fun s ↦ (S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) volume A B := by
    convert (hLag.sub hScalar).const_mul 2 using 1
    funext s
    dsimp only [lRegularizedLagrangian]
    ring
  have hEnergyShift : IntervalIntegrable
      (fun r ↦ (S.base.metric (tau r)).inner (beta r)
        (lVelocity (I := I) alpha (A + r)) (lVelocity (I := I) alpha (A + r)))
        volume 0 L := by
    simpa only [L, sub_self] using
      (IntervalIntegrable.comp_add_left_iff (a := A) (b := B) (c := A)).2 hEnergy
  have hInt : Integrable (fun r ↦ (S.family.metric (tau r)).inner (beta r)
      ((mfderiv 𝓘(ℝ, ℝ) I beta r : ℝ →L[ℝ] _) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I beta r : ℝ →L[ℝ] _) (1 : ℝ))) (timeMeasure L) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL] at hEnergyShift
    apply hEnergyShift.congr
    filter_upwards [hmdiff] with r hr
    have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ A + s) r :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((hasDerivAt_id r).const_add A).differentiableAt
    have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ A + s) r) (1 : ℝ) = 1 := by
      rw [mfderiv_eq_fderiv]
      exact ((hasDerivAt_id r).const_add A).deriv
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
      (I'' := I) r hr hadd (1 : ℝ)
    rw [hd] at hcomp
    change (S.family.metric (tau r)).inner (beta r)
      ((mfderiv 𝓘(ℝ, ℝ) I alpha (A + r)) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I alpha (A + r)) (1 : ℝ)) = _
    rw [show (mfderiv 𝓘(ℝ, ℝ) I beta r) (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) I alpha (A + r)) (1 : ℝ) from hcomp]
  exact MetricConnectionFamilyOn.exists_timeH1_extChartAt_of_carrier S.family hMet p beta tau hfAC hsrcShift
    (continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2))
    (fun r hr ↦ hreg _ (hmaps hr)) hInt

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/Sobolev.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Construction/Sobolev.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M] [PreconnectedSpace M] {D : RealTimeInterval}

theorem exists_timeH1_chart_partition_of_intervalIntegrable_lRegularizedLagrangian
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : ℝ) (hab : a ≤ b) (alpha : ℝ → M)
    (hAC : let _ : PseudoMetricSpace M := (S.base.metric T).toPseudoMetricSpace;
      AbsolutelyContinuousOnInterval alpha a b)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume a b)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      t 0 = a ∧ Monotone t ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo alpha (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r)))
        (Icc 0 (partitionIntervalLength t i))) ∧
      ∀ i, (u i).deriv =ᵐ[timeMeasure (partitionIntervalLength t i)]
        deriv (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r))) := by
  let _ : PseudoMetricSpace M := (S.base.metric T).toPseudoMetricSpace
  have hc : ContinuousOn alpha (Icc a b) :=
    (uniformContinuousOn_of_absolutelyContinuousOnInterval hAC).continuousOn.mono Icc_subset_uIcc
  obtain ⟨q, hq0, hqmono, ⟨m, hqm⟩, hpieces⟩ := Geometry.exists_chart_subdivision (H := H) hab hc
  let t : Fin (m + 1) → ℝ := fun i ↦ (q i).1
  have htmono : Monotone t := fun i j hij ↦ hqmono hij
  have ht0 : t 0 = a := congrArg Subtype.val hq0
  have htlast : t (Fin.last m) = b := congrArg Subtype.val (hqm m le_rfl)
  choose p hp using fun i : Fin m ↦ hpieces i
  have hseg (i : Fin m) : t i.castSucc ≤ t i.succ := htmono Fin.castSucc_lt_succ.le
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    intro s hs
    exact ⟨(q i.castSucc).property.1.trans hs.1, hs.2.trans (q i.succ).property.2⟩
  have hsrc (i : Fin m) : MapsTo alpha
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source := by
    simpa only [t, Fin.val_castSucc, Fin.val_succ] using hp i
  have hACi (i : Fin m) : AbsolutelyContinuousOnInterval alpha (t i.castSucc) (t i.succ) :=
    hAC.mono (by simpa only [uIcc_of_le (hseg i), uIcc_of_le hab] using hsub i)
  choose u hu using fun i : Fin m ↦
    exists_timeH1_extChartAt_of_intervalIntegrable_lRegularizedLagrangian
      S hMet hSc T (t i.castSucc) (t i.succ) (hseg i) alpha (p i) (hACi i) (hsrc i)
      (hLag.mono_set (by simpa only [uIcc_of_le (hseg i), uIcc_of_le hab] using hsub i))
      (fun s hs ↦ hreg s (hsub i hs))
  exact ⟨m, t, p, u, ht0, htmono, htlast, hsrc, fun i ↦ (hu i).1, fun i ↦ (hu i).2⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem exists_timeH1_chart_partition_of_absolutelyContinuousOnInterval
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : ℝ) (hab : a ≤ b) (alpha : ℝ → M)
    (hAC : Manifold.absolutelyContinuousOnInterval I alpha a b)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume a b)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      t 0 = a ∧ Monotone t ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo alpha (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r)))
        (Icc 0 (partitionIntervalLength t i))) ∧
      ∀ i, (u i).deriv =ᵐ[timeMeasure (partitionIntervalLength t i)]
        deriv (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r))) := by
  have hc : ContinuousOn alpha (Icc a b) :=
    hAC.1.mono Icc_subset_uIcc
  obtain ⟨q, hq0, hqmono, ⟨m, hqm⟩, hpieces⟩ := Geometry.exists_chart_subdivision (H := H) hab hc
  let t : Fin (m + 1) → ℝ := fun i ↦ (q i).1
  have htmono : Monotone t := fun i j hij ↦ hqmono hij
  have ht0 : t 0 = a := congrArg Subtype.val hq0
  have htlast : t (Fin.last m) = b := congrArg Subtype.val (hqm m le_rfl)
  choose p hp using fun i : Fin m ↦ hpieces i
  have hseg (i : Fin m) : t i.castSucc ≤ t i.succ := htmono Fin.castSucc_lt_succ.le
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    intro s hs
    exact ⟨(q i.castSucc).property.1.trans hs.1, hs.2.trans (q i.succ).property.2⟩
  have hsrc (i : Fin m) : MapsTo alpha
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source := by
    simpa only [t, Fin.val_castSucc, Fin.val_succ] using hp i
  have hACi (i : Fin m) : Manifold.absolutelyContinuousOnInterval I alpha (t i.castSucc) (t i.succ) :=
    Manifold.absolutelyContinuousOnInterval_mono hAC (by simpa only [uIcc_of_le (hseg i), uIcc_of_le hab] using hsub i)
  choose u hu using fun i : Fin m ↦
    exists_timeH1_extChartAt_of_absolutelyContinuousOnInterval
      S hMet hSc T (t i.castSucc) (t i.succ) (hseg i) alpha (p i) (hACi i) (hsrc i)
      (hLag.mono_set (by simpa only [uIcc_of_le (hseg i), uIcc_of_le hab] using hsub i))
      (fun s hs ↦ hreg s (hsub i hs))
  exact ⟨m, t, p, u, ht0, htmono, htlast, hsrc, fun i ↦ (hu i).1, fun i ↦ (hu i).2⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Construction/Sobolev.lean ======
