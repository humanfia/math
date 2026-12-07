-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimMetricTimeControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedMetricTimeControl.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimMetricControl
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedScalarCompactControl
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedFlowSlices

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimMetricTimeControl.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

universe u uE uH

section Metric

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

private local instance timeControlMetricC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem metric_inner_time_difference_le_of_ricci_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b C : ℝ} (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (x : M) (v : TangentSpace I x)
    (hRic : ∀ q ∈ Ioo a b, ‖S.ricciAt q x (vec2 v v)‖ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |(S.base.metric t).inner x v v - (S.base.metric s).inner x v v| ≤
      (2 * C) * |t - s| := by
  let f : ℝ → ℝ := fun q => (S.base.metric q).inner x v v
  have hcont : ContinuousOn f D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := {q : ℝ // q ∈ D.carrier}) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun q => q.2) continuous_const
      (v := fun i _ => vec2 v v i) (fun _ => continuous_const)
  have hderiv (q : ℝ) (hq : q ∈ Ioo a b) :
      HasDerivAt f ((-2 : ℝ) * S.ricciAt q x (vec2 v v)) q :=
    metricDerivAt (I := I) S hS ⟨q, hreg hq⟩ x v v
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    intro q hq
    have hq' : q ∈ Ioo a b := by simpa only [interior_Icc] using hq
    exact (hderiv q hq').differentiableAt.differentiableWithinAt
  have hbound (q : ℝ) (hq : q ∈ interior (Icc a b)) : |deriv f q| ≤ 2 * C := by
    have hq' : q ∈ Ioo a b := by simpa only [interior_Icc] using hq
    rw [(hderiv q hq').deriv, ← Real.norm_eq_abs, norm_mul]
    norm_num only [norm_neg, Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hRic q hq') (by norm_num)
  have hordered (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b)
      (hst : s ≤ t) : |f t - f s| ≤ (2 * C) * |t - s| := by
    have hupper := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
      (hcont.mono hslab) hdiff (fun q hq => (abs_le.mp (hbound q hq)).2) s hs t ht hst
    have hlower := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
      (hcont.mono hslab) hdiff (fun q hq => (abs_le.mp (hbound q hq)).1) s hs t ht hst
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  rcases le_total s t with hst | hts
  · exact hordered s hs t ht hst
  · simpa only [abs_sub_comm] using hordered t ht s hs hts

end Metric

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : RealTimeInterval}

private local instance timeControlTopology (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    TopologicalSpace F.M := F.topology
private local instance timeControlCharted (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    ChartedSpace H F.M := F.charted
private local instance timeControlSmooth (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    IsManifold I ∞ F.M := F.smooth
private local instance timeControlT2 (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    T2Space F.M := F.t2

theorem KLim.metric_inner_time_difference_le
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa C a s t : ℝ}
    (hK : KLim kappa F) (hs : s ∈ Icc a 0) (ht : t ∈ Icc a 0)
    (x : F.M) (hC : F.S.scalar 0 x ≤ C) (v : TangentSpace I x) :
    |(F.S.base.metric t).inner x v v - (F.S.base.metric s).inner x v v| ≤
      ((C * Real.exp (C * (-a))) * (F.S.base.metric 0).inner x v v) * |t - s| := by
  have hslab : Icc a 0 ⊆ D.carrier := by
    intro q hq
    simpa only [hK.carrier_eq, mem_Iic] using hq.2
  have hreg : Ioo a 0 ⊆ D.regular := by
    intro q hq
    simpa only [hK.regular_eq, mem_Iio] using hq.2
  have hRic (q : ℝ) (hq : q ∈ Ioo a 0) :
      ‖F.S.ricciAt q x (vec2 v v)‖ ≤
        ((C / 2) * Real.exp (C * (-a))) * (F.S.base.metric 0).inner x v v :=
    hK.ricci_energy_bound_on_backward_slab ⟨hq.1.le, hq.2.le⟩ x hC v le_rfl
  have h := metric_inner_time_difference_le_of_ricci_bound
    F.S F.isSolution hslab hreg x v hRic hs ht
  convert h using 1
  ring

end Pointed

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimMetricTimeControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedMetricTimeControl.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance pointedTimeTopology {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
private local instance pointedTimeCharted {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
private local instance pointedTimeSmooth {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance pointedTimeC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance pointedTimeT2 {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

private local instance pointedTimeMetricTopology
    (F : PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace F.M := F.topology
private local instance pointedTimeMetricCharted
    (F : PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H F.M := F.charted
private local instance pointedTimeMetricSmooth
    (F : PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ F.M := F.smooth
private local instance pointedTimeMetricC1
    (F : PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance pointedTimeMetricT2
    (F : PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space F.M := F.t2

theorem exists_pointed_metric_time_modulus_on_compact
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (C : MetricConvergenceData (I := I) (Phi.atTime (L := L) 0))
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) 0) k)
    (K : Set L.M) (hK : IsCompact K) (a : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, K ⊆ Phi.source i ∧
      ∀ s ∈ Icc a 0, ∀ t ∈ Icc a 0, ∀ x ∈ K, ∀ v : TangentSpace I x,
        |((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) -
          ((X.term (phi i)).S.base.metric s).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v)| ≤
          B * (L.S.base.metric 0).inner x v v * |t - s| := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    have hdim := (hsource 0).dimension_ge_two
    omega⟩
  obtain ⟨C0, hC0, hscalar⟩ := exists_pointed_scalar_bound_on_compact C hcanonical K hK
  have href : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcanonical k]
    rfl
  obtain ⟨k0, hk0⟩ := exists_pointed_full_ambient_quadratic_control
    C href K hK 1 zero_lt_one
  refine ⟨2 * C0 * Real.exp (C0 * (-a)), by positivity, ?_⟩
  filter_upwards [hscalar, Filter.eventually_ge_atTop k0] with i hi hik
  refine ⟨hi.1, fun s hs t ht x hx v => ?_⟩
  have hquad := (hk0 i hik).2 x hx v
  have hterminal : ((X.term (phi i)).S.base.metric 0).inner (Phi.map i x)
      (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) ≤
        2 * (L.S.base.metric 0).inner x v v := by
    have hupper := (abs_le.mp hquad).2
    change ((X.term (phi i)).S.base.metric 0).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) -
      (L.S.base.metric 0).inner x v v ≤ (1 : ℝ) * (L.S.base.metric 0).inner x v v at hupper
    linarith
  have hscalarSource : (X.term (phi i)).S.scalar 0 (Phi.map i x) ≤ C0 :=
    (le_abs_self _).trans (hi.2 x hx)
  have htime := (hsource (phi i)).metric_inner_time_difference_le
    hs ht (Phi.map i x) hscalarSource (mfderiv I I (Phi.map i) x v)
  apply htime.trans
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hterminal
      (by positivity : 0 ≤ C0 * Real.exp (C0 * (-a)))) (abs_nonneg (t - s))
  convert hmul using 1
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedMetricTimeControl.lean ======
