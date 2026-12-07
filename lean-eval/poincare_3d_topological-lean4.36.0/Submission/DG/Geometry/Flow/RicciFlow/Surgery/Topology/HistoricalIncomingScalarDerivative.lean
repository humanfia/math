-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/Bounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Scaling/ScalarDerivativeTransport.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoricalIncomingScalarDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Submission.DG.Analysis.ODE.QuadraticBackwardBound
import Submission.DG.Geometry.Curvature.Metric.Scaling
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Curvature.ScalarGradientTransport
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/Bounds.lean ======
section


open Filter Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem HasDerivWithinAt.norm_le_of_eventually_norm_deriv_le
    {f : ℝ → F} {f' : F} {g : ℝ → ℝ} {b : ℝ}
    (hf : HasDerivWithinAt f f' (Iic b) b)
    (hdiff : ∀ᶠ t in 𝓝[<] b, DifferentiableAt ℝ f t)
    (hg : ContinuousWithinAt g (Iio b) b)
    (hbound : ∀ᶠ t in 𝓝[<] b, ‖_root_.deriv f t‖ ≤ g t) :
    ‖f'‖ ≤ g b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro C hC
  have hbnd : ∀ᶠ t in 𝓝[<] b, DifferentiableAt ℝ f t ∧ ‖_root_.deriv f t‖ ≤ C := by
    filter_upwards [hdiff, hbound, hg.eventually (gt_mem_nhds hC)] with t ht ht' htC
    exact ⟨ht, ht'.trans htC.le⟩
  obtain ⟨a, hab, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hbnd
  have hlim : Tendsto (slope f b) (𝓝[<] b) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Iio b)).mp
      (hf.mono Iio_subset_Iic_self)
  apply le_of_tendsto hlim.norm
  filter_upwards [Ioo_mem_nhdsLT hab] with r hr
  have hcont : ContinuousOn f (Icc r b) := by
    intro s hs
    rcases hs.2.eq_or_lt with hsb | hsb
    · subst s
      exact hf.continuousWithinAt.mono (fun _ hu => hu.2)
    · exact (ha ⟨hr.1.trans_le hs.1, hsb⟩).1.continuousAt.continuousWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
    (fun s hs => (ha ⟨hr.1.trans_le hs.1, hs.2⟩).1.hasDerivAt.hasDerivWithinAt)
    (fun s hs => (ha ⟨hr.1.trans_le hs.1, hs.2⟩).2)
    b ⟨hr.2.le, le_rfl⟩
  rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hr.2), neg_sub, norm_sub_rev,
    mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (sub_pos.mpr hr.2)).mpr hmv

theorem HasDerivAt.norm_le_of_eventually_norm_deriv_le
    {f : ℝ → F} {f' : F} {g : ℝ → ℝ} {b : ℝ}
    (hf : HasDerivAt f f' b)
    (hdiff : ∀ᶠ t in 𝓝[<] b, DifferentiableAt ℝ f t)
    (hg : ContinuousWithinAt g (Iio b) b)
    (hbound : ∀ᶠ t in 𝓝[<] b, ‖_root_.deriv f t‖ ≤ g t) :
    ‖f'‖ ≤ g b :=
  hf.hasDerivWithinAt.norm_le_of_eventually_norm_deriv_le hdiff hg hbound

namespace DifferentialGeometry.Analysis

theorem norm_deriv_le_of_finite_exception
    {f : ℝ → F} {g : ℝ → ℝ} {s E : Set ℝ} (hs : IsOpen s) (hE : E.Finite)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ f t) (hg : ContinuousOn g s)
    (hbound : ∀ t ∈ s, t ∉ E → ‖deriv f t‖ ≤ g t) :
    ∀ t ∈ s, ‖deriv f t‖ ≤ g t := by
  intro t ht
  have hs' : ∀ᶠ r in 𝓝[<] t, r ∈ s :=
    mem_nhdsWithin_of_mem_nhds (hs.mem_nhds ht)
  have hE' : ∀ᶠ r in 𝓝[<] t, r ∉ E :=
    ((nhdsLT_le_nhdsNE t).trans (nhdsNE_le_cofinite t)) hE.compl_mem_cofinite
  apply (hdiff t ht).hasDerivAt.norm_le_of_eventually_norm_deriv_le
  · exact hs'.mono fun r hr => hdiff r hr
  · exact ((hg t ht).continuousAt (hs.mem_nhds ht)).continuousWithinAt
  · filter_upwards [hs', hE'] with r hr hrE
    exact hbound r hr hrE

theorem abs_deriv_le_quadratic_of_finite_exception
    {f : ℝ → ℝ} {a b C q : ℝ} {E : Set ℝ} (hE : E.Finite)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hbound : ∀ t ∈ Ioo a b, t ∉ E → q < f t → |deriv f t| ≤ C * (f t) ^ 2) :
    ∀ t ∈ Ioo a b, q < f t → |deriv f t| ≤ C * (f t) ^ 2 := by
  intro t ht hqt
  have hs : ∀ᶠ r in 𝓝[<] t, r ∈ Ioo a b :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
  have hE' : ∀ᶠ r in 𝓝[<] t, r ∉ E :=
    ((nhdsLT_le_nhdsNE t).trans (nhdsNE_le_cofinite t)) hE.compl_mem_cofinite
  have hq : ∀ᶠ r in 𝓝[<] t, q < f r :=
    ((hdiff t ht).continuousAt.eventually (lt_mem_nhds hqt)).filter_mono nhdsWithin_le_nhds
  have hg : ContinuousAt (fun r => C * (f r) ^ 2) t :=
    continuousAt_const.mul ((hdiff t ht).continuousAt.pow 2)
  have hb : ∀ᶠ r in 𝓝[<] t, ‖deriv f r‖ ≤ C * (f r) ^ 2 := by
    filter_upwards [hs, hE', hq] with r hr hrE hqr
    simpa only [Real.norm_eq_abs] using hbound r hr hrE hqr
  simpa only [Real.norm_eq_abs] using
    (hdiff t ht).hasDerivAt.norm_le_of_eventually_norm_deriv_le
      (hs.mono fun r hr => hdiff r hr) hg.continuousWithinAt hb

theorem abs_derivWithin_Iic_le_mul_sq_of_interior_bound
    (f : ℝ → ℝ) {a b C q : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ r ∈ Ioo a b, DifferentiableAt ℝ f r)
    (hq : q < f b)
    (hbound : ∀ r ∈ Ioo a b, q < f r → |deriv f r| ≤ C * (f r) ^ 2) :
    |derivWithin f (Iic b) b| ≤ C * (f b) ^ 2 := by
  have hf : ContinuousWithinAt f (Iio b) b := by
    have hh := (hcont b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hab] at hh
  have hg : ContinuousWithinAt (fun r => C * (f r) ^ 2) (Iio b) b :=
    continuousWithinAt_const.mul (hf.pow 2)
  have hb : ∀ᶠ r in 𝓝[<] b, ‖deriv f r‖ ≤ C * (f r) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT hab, hf.eventually_const_lt hq] with r hr hqr
    simpa only [Real.norm_eq_abs] using hbound r hr hqr
  by_cases hd : DifferentiableWithinAt ℝ f (Iic b) b
  · simpa only [Real.norm_eq_abs] using
      hd.hasDerivWithinAt.norm_le_of_eventually_norm_deriv_le
        (by
          filter_upwards [Ioo_mem_nhdsLT hab] with r hr
          exact hdiff r hr) hg hb
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd, abs_zero]
    exact ge_of_tendsto hg (hb.mono fun r hr => (norm_nonneg (deriv f r)).trans hr)

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/Bounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Scaling/ScalarDerivativeTransport.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem SolutionOn.abs_derivWithin_scalar_le_of_parabolic_localPullMetric
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (gflow : ℝ → SmoothRiemannianMetric J N) (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I J ∞ Phi) {T Q a b s C : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ u ∈ Icc a b, S.base.metric u =
      localPullMetric (scaleMetric Q hQ (gflow (T + u / Q))) Phi hPhi)
    (hcarrier : Icc a b ⊆ D.carrier) (hs : s ∈ Ioc a b) (x : M)
    (hbound : |derivWithin (fun u => S.scalar u x) (Iic s) s| ≤ C * S.scalar s x ^ 2) :
    |derivWithin (fun t => metricScalarAt (gflow t) (Phi x))
        (Iic (T + s / Q)) (T + s / Q)| ≤
      C * metricScalarAt (gflow (T + s / Q)) (Phi x) ^ 2 := by
  have hscalar : EqOn (fun u => S.scalar u x)
      (fun u => Q⁻¹ * metricScalarAt (gflow (T + u / Q)) (Phi x)) (Icc a b) := by
    intro u hu
    change metricScalarAt (S.base.metric u) x = Q⁻¹ * metricScalarAt (gflow (T + u / Q)) (Phi x)
    rw [hmetric u hu, metricScalarAt_localPull, metricScalarAt_scaleMetric]
  have hf := Analysis.differentiableWithinAt_of_eqOn_comp_affine_Icc
    (f := fun t => metricScalarAt (gflow t) (Phi x)) (T := T) hQ
    (hS.scalarTime (show s ∈ Icc a b from ⟨hs.1.le, hs.2⟩) hcarrier x) hscalar hs
  exact (Analysis.abs_derivWithin_le_sq_iff_of_eqOn_comp_affine_Icc hQ hf hscalar hs).mpr hbound

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Scaling/ScalarDerivativeTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoricalIncomingScalarDerivative.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

private local instance {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)}
    {hle : first ≤ last} {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorIncomingFootprint first last hle G K) := by
  let _ : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel (H.backwardSurvivorDomain first last hle).isOpen)
  let _ : SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorIncomingDomain first last hle G).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K).isOpen)

private theorem exists_old_event_of_mem_Ioo_not_mem_range
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
    {t : ℝ} (ht : t ∈ Ioo (H.time first) (H.time last))
    (hne : t ∉ Set.range H.time) :
    ∃ j : Fin H.eventCount, first ≤ j.castSucc ∧ j.succ ≤ last ∧
      t ∈ Ioo (H.time j.castSucc) (H.time j.succ) := by
  let tH : Icc (0 : ℝ) H.horizon :=
    ⟨t, (H.time_nonneg first).trans ht.1.le, ht.2.le.trans (H.time_le_horizon_at last)⟩
  let k := H.activeStage tH
  have hk : k < last := by
    apply H.time_strictMono.lt_iff_lt.mp
    exact (H.activeStage_time_le tH).trans_lt ht.2
  have hkfirst : first ≤ k := H.le_activeStage tH first ht.1.le
  let j : Fin H.eventCount := ⟨k.val, by have := last.isLt; change k.val < H.eventCount; omega⟩
  refine ⟨j, hkfirst, hk, ?_, ?_⟩
  · exact lt_of_le_of_ne (H.activeStage_time_le tH) (fun he => hne ⟨j.castSucc, he⟩)
  · exact H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)

variable {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
  [IsManifold I ∞ M] [T2Space M]

theorem abs_derivWithin_scalar_parabolic_backwardSurvivorIncomingFootprint_le
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (Phi : M → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph I ThreeModel ∞ Phi)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {Q θ q : ℝ} {C : ℝ≥0} (hQ : 0 < Q)
    (hmetric : ∀ v ∈ Icc (-θ) 0, S.base.metric v =
      localPullMetric (scaleMetric Q hQ (gflow (s + v / Q))) Phi hPhi)
    (hS : IsSolutionOn S) (hcarrier : Ioo (-θ) 0 ⊆ D.carrier)
    (hstart : H.time first ≤ s - θ / Q)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hfinal : ∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
      q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    {v : ℝ} (hv : v ∈ Ioo (-θ) 0) (x : M) (hhigh : q / Q < S.scalar v x) :
    |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2 := by
  let A : Set ℝ := (fun t => Q * (t - s)) '' Set.range H.time
  have hA : A.Finite := (Set.finite_range H.time).image _
  have hdiff (w : ℝ) (hw : w ∈ Ioo (-θ) 0) :
      DifferentiableAt ℝ (fun a => S.scalar a x) w :=
    (hS.scalarTime hw hcarrier x).differentiableAt (Ioo_mem_nhds hw.1 hw.2)
  have hderiv (w : ℝ) (hw : w ∈ Ioo (-θ) 0) :
      derivWithin (fun a => S.scalar a x) (Iic w) w = deriv (fun a => S.scalar a x) w :=
    (hdiff w hw).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic w)
  rw [hderiv v hv]
  apply DifferentialGeometry.Analysis.abs_deriv_le_quadratic_of_finite_exception
    hA hdiff ?_ v hv hhigh
  intro w hw hwA hwhigh
  have hphysical : s + w / Q ∈ Ioo (H.time first) s := by
    have hlo := div_lt_div_of_pos_right hw.1 hQ
    have hhi := div_neg_of_neg_of_pos hw.2 hQ
    simp only [neg_div] at hlo
    constructor <;> linarith
  have hnot : s + w / Q ∉ Set.range H.time := by
    intro ht
    apply hwA
    refine ⟨s + w / Q, ht, ?_⟩
    dsimp only
    field_simp
    ring
  rw [← hderiv w hw]
  by_cases hlt : s + w / Q < H.time last
  · obtain ⟨j, hf, hl, ht⟩ := exists_old_event_of_mem_Ioo_not_mem_range H first last
      ⟨hphysical.1, hlt⟩ hnot
    let y := H.backwardSurvivorMap first last hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl) (Phi x).val.val
    let r := fun t => (H.event j).incoming.flow.scalar t y
    have heq : (fun a => S.scalar a x) =ᶠ[𝓝 w] (fun a => Q⁻¹ * r (s + a / Q)) := by
      have htime : ContinuousAt (fun a : ℝ => s + a / Q) w := by fun_prop
      filter_upwards [Ioo_mem_nhds hw.1 hw.2,
        htime.eventually (Ioo_mem_nhds ht.1 ht.2)] with a ha hta
      change metricScalarAt (S.base.metric a) x = _
      rw [hmetric a ⟨ha.1.le, ha.2.le⟩, metricScalarAt_localPull, metricScalarAt_scaleMetric,
        hslabs j hf hl _ ⟨hta.1.le, hta.2.le⟩,
        CheegerGromovCompactness.metricScalarAt_restrictOpen,
        CheegerGromovCompactness.metricScalarAt_restrictOpen,
        backwardSurvivorSlabMetric, metricScalarAt_localPull,
        (H.event j).terminal.extendedMetric_before hta.2,
        CheegerGromovCompactness.metricScalarAt_restrictOpen]
      rfl
    have hdr : DifferentiableWithinAt ℝ r (Iic (s + w / Q)) (s + w / Q) :=
      ((H.event j).incoming.equation.scalarTime ht Ioo_subset_Ico_self y).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2) |>.differentiableWithinAt
    rw [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds]
    apply DifferentialGeometry.Analysis.abs_derivWithin_comp_affine_le_sq hQ hdr
      (hbound j hf hl y _ ht)
    rwa [← heq.eq_of_nhds]
  · have ht : s + w / Q ∈ Ioo (H.time last) s := by
      refine ⟨lt_of_le_of_ne (not_lt.mp hlt) ?_, hphysical.2⟩
      intro he
      exact hnot ⟨last, he⟩
    let y := (H.backwardSurvivorIncomingFootprintMap first last hle G K (Phi x)).val
    let r := fun t => G.flow.scalar t y
    have heq : (fun a => S.scalar a x) =ᶠ[𝓝 w] (fun a => Q⁻¹ * r (s + a / Q)) := by
      have htime : ContinuousAt (fun a : ℝ => s + a / Q) w := by fun_prop
      filter_upwards [Ioo_mem_nhds hw.1 hw.2,
        htime.eventually (Ioo_mem_nhds ht.1 ht.2)] with a ha hta
      change metricScalarAt (S.base.metric a) x = _
      rw [hmetric a ⟨ha.1.le, ha.2.le⟩, metricScalarAt_localPull, metricScalarAt_scaleMetric,
        hlast _ ⟨hta.1.le, hta.2.le⟩,
        CheegerGromovCompactness.metricScalarAt_restrictOpen,
        backwardSurvivorIncomingMetric, metricScalarAt_localPull,
        L.extendedMetric_before hta.2, CheegerGromovCompactness.metricScalarAt_restrictOpen]
      rfl
    have hdr : DifferentiableWithinAt ℝ r (Iic (s + w / Q)) (s + w / Q) :=
      (G.equation.scalarTime ht Ioo_subset_Ico_self y).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2) |>.differentiableWithinAt
    rw [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds]
    apply DifferentialGeometry.Analysis.abs_derivWithin_comp_affine_le_sq hQ hdr (hfinal y _ ht)
    rwa [← heq.eq_of_nhds]

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  (gflow : ℝ → SmoothRiemannianMetric ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G))

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_old_slab
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (hslab : ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G))
    {t : ℝ} (ht : t ∈ Ioo (H.time j.castSucc) (H.time j.succ))
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝 t]
      (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) x.val)) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
  rw [hslab v hv,
    CheegerGromovCompactness.metricScalarAt_restrictOpen,
    backwardSurvivorSlabMetric, metricScalarAt_localPull,
    (H.event j).terminal.extendedMetric_before hv.2,
    CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_incoming_slab
    (L : G.TerminalLimitMetric)
    (hlast : ∀ t ∈ Ioo (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    {t : ℝ} (ht : t ∈ Ioo (H.time last) s)
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝 t]
      (fun v => G.flow.scalar v x.val.val) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
  rw [hlast v hv, backwardSurvivorIncomingMetric,
    metricScalarAt_localPull, L.extendedMetric_before hv.2,
    CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl


section

variable {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
  [IsManifold I ∞ M] [T2Space M]
  (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  (gflow : ℝ → SmoothRiemannianMetric ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G))
  (Phi : M → H.backwardSurvivorIncomingDomain first last hle G)
  (hPhi : IsLocalDiffeomorph I ThreeModel ∞ Phi)
  {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
  {T Q a b v C : ℝ} (hQ : 0 < Q)
  (hmetric : ∀ u ∈ Icc a b, S.base.metric u =
    localPullMetric (scaleMetric Q hQ (gflow (T + u / Q))) Phi hPhi)
  (hcarrier : Icc a b ⊆ D.carrier) (hv : v ∈ Ioc a b) (x : M)
  (hbound : |derivWithin (fun u => S.scalar u x) (Iic v) v| ≤ C * S.scalar v x ^ 2)

include hS hmetric hcarrier hv hbound in
theorem abs_derivWithin_scalar_old_slab_le_of_parabolic_backwardSurvivorIncomingDomain
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (hslab : ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G))
    (ht : T + v / Q ∈ Ioo (H.time j.castSucc) (H.time j.succ)) :
    let y := H.backwardSurvivorMap first last hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl) (Phi x).val
    |derivWithin (fun t => (H.event j).incoming.flow.scalar t y)
        (Iic (T + v / Q)) (T + v / Q)| ≤
      C * (H.event j).incoming.flow.scalar (T + v / Q) y ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_old_slab
    first last hle G gflow j hf hl hslab ht (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rwa [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds] at hb

include hS hmetric hcarrier hv hbound in
theorem abs_derivWithin_scalar_incoming_slab_le_of_parabolic_backwardSurvivorIncomingDomain
    (L : G.TerminalLimitMetric)
    (hlast : ∀ t ∈ Ioo (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (ht : T + v / Q ∈ Ioo (H.time last) s) :
    |derivWithin (fun t => G.flow.scalar t (Phi x).val.val)
        (Iic (T + v / Q)) (T + v / Q)| ≤
      C * G.flow.scalar (T + v / Q) (Phi x).val.val ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_incoming_slab
    first last hle G gflow L hlast ht (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rwa [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds] at hb


end


theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) t)
    (x : H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl)) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝[Iic s] s]
      (fun v => A.flow.scalar v x.val.val) := by
  filter_upwards [Icc_mem_nhdsLE_of_mem (show s ∈ Ioc (H.time last) s from ⟨A.lt, le_rfl⟩)]
    with t ht
  rw [hlast t ht, backwardSurvivorIncomingMetric, metricScalarAt_localPull,
    A.endpointTerminalLimitMetric_extendedMetric_of_le ht.2,
    CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl



theorem abs_derivWithin_scalar_closed_slab_endpoint_le_of_parabolic_backwardSurvivorIncomingDomain
    {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
    [IsManifold I ∞ M] [T2Space M]
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) t)
    (Phi : M → H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl))
    (hPhi : IsLocalDiffeomorph I ThreeModel ∞ Phi)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T Q a b v C : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ u ∈ Icc a b, S.base.metric u =
      localPullMetric (scaleMetric Q hQ (gflow (T + u / Q))) Phi hPhi)
    (hcarrier : Icc a b ⊆ D.carrier) (hv : v ∈ Ioc a b) (hclock : T + v / Q = s)
    (x : M)
    (hbound : |derivWithin (fun u => S.scalar u x) (Iic v) v| ≤ C * S.scalar v x ^ 2) :
    |derivWithin (fun t => A.flow.scalar t (Phi x).val.val) (Iic s) s| ≤
      C * A.flow.scalar s (Phi x).val.val ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    first last hle A gflow hlast (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rw [hclock] at hb
  rwa [heq.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl),
    heq.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)] at hb



theorem scalar_gradient_bound_closed_slab_endpoint_of_backwardSurvivorIncomingMetric
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (g : SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hg : g = H.backwardSurvivorIncomingMetric first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) s)
    (x : H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl)) {C : ℝ}
    (hbound : ∀ v : TangentSpace ThreeModel x,
      |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
        C * metricScalarAt g x * Real.sqrt (metricScalarAt g x) * Real.sqrt (g.inner x v v)) :
    ∀ w : TangentSpace ThreeModel x.val.val,
      |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (A.flow.scalar s) x.val.val w)| ≤
        C * A.flow.scalar s x.val.val * Real.sqrt (A.flow.scalar s x.val.val) *
          Real.sqrt ((A.flow.base.metric s).inner x.val.val w w) := by
  let G := A.restrictIncoming le_rfl A.lt le_rfl
  let V := H.backwardSurvivorIncomingDomain first last hle G
  let f : V → (H.stage last).Carrier := fun y => y.val.val
  have hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (H.backwardSurvivorDomain first last hle))
      (isLocalDiffeomorph_subtype_val V)
  have hmetric : g = localPullMetric (scaleMetric 1 zero_lt_one (A.flow.base.metric s)) f hf := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [hg, backwardSurvivorIncomingMetric, localPullMetric_inner,
      A.endpointTerminalLimitMetric_extendedMetric_of_le le_rfl,
      SmoothRiemannianMetric.restrictOpen_inner, H.backwardSurvivorIncomingMap_mfderiv,
      localPullMetric_inner, scaleMetric_inner, one_mul]
    have hd : mfderiv ThreeModel ThreeModel f y = ContinuousLinearMap.id ℝ ThreeSpace := by
      change mfderiv ThreeModel ThreeModel (fun z : V => z.val.val) y = _
      rw [mfderiv_subtypeVal_comp, mfderiv_subtype_val]
    rw [hd]
    rfl
  have hb := hbound
  rw [hmetric] at hb
  exact scalar_gradient_bound_of_localPull_scaleMetric (A.flow.base.metric s) f hf zero_lt_one x hb


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoricalIncomingScalarDerivative.lean ======
