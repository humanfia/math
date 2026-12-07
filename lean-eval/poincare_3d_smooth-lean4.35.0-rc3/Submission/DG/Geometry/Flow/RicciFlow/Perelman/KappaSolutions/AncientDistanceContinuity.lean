-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/Regularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientDistanceRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientDistanceContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Submission.DG.Geometry.Metric.Family.DistanceRegularity
import Submission.DG.Geometry.Metric.Distance.Finiteness
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.QuadraticForm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.DG.Geometry.Metric.Family.DistanceContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/Regularity.lean ======
section


noncomputable section

open Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_lipschitzOnWith_riemannianEDistOf_toReal_of_abs_ricciTensor_le
    [PreconnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T a b K : ℝ} (hreg : Icc (T - b) (T - a) ⊆ D.regular)
    (hric : ∀ q ∈ Icc (T - b) (T - a), ∀ z : M, ∀ v : TangentSpace I z,
      |ricciTensor (S.base.metric q) z v v| ≤ K * (S.base.metric q).inner z v v)
    (x y : ℝ → M) (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 1 x (Icc a b))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ) I 1 y (Icc a b)) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun u => (riemannianEDistOf (S.base.metric (T - u)) (x u) (y u)).toReal)
      (Icc a b) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hpde : ∀ q ∈ Icc (T - b) (T - a), ∀ z : M, ∀ v : TangentSpace I z,
      HasDerivWithinAt (fun u => (S.base.metric u).inner z v v)
        (-2 * ricciTensor (S.base.metric q) z v v) (Icc (T - b) (T - a)) q := by
    intro q hq z v
    have hraw := metricDerivAt S hS ⟨q, hreg hq⟩ z v v
    simpa [SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using
      hraw.hasDerivWithinAt (s := Icc (T - b) (T - a))
  have htime (u : ℝ) (hu : u ∈ Icc a b) : T - u ∈ Icc (T - b) (T - a) :=
    ⟨sub_le_sub_left hu.2 T, sub_le_sub_left hu.1 T⟩
  apply exists_lipschitzOnWith_riemannianEDistOf_toReal_of_le_exp_mul_of_contMDiffOn
    (fun u => S.base.metric (T - u)) (K := K) _ x y hx hy
    (riemannianEDistOf_ne_top _ _ _)
  intro u hu v hv p q
  have hed := (riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le
    (fun u => S.base.metric u) hpde hric (htime u hu) (htime v hv) p q).2
  simpa only [show (T - u) - (T - v) = v - u by ring, abs_sub_comm v u] using hed

theorem absolutelyContinuousOnInterval_riemannianEDistOf_toReal_of_abs_ricciTensor_le
    [PreconnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T a b K : ℝ} (hab : a ≤ b) (hreg : Icc (T - b) (T - a) ⊆ D.regular)
    (hric : ∀ q ∈ Icc (T - b) (T - a), ∀ z : M, ∀ v : TangentSpace I z,
      |ricciTensor (S.base.metric q) z v v| ≤ K * (S.base.metric q).inner z v v)
    (x y : ℝ → M) (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 1 x (Icc a b))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ) I 1 y (Icc a b)) :
    AbsolutelyContinuousOnInterval
      (fun u => (riemannianEDistOf (S.base.metric (T - u)) (x u) (y u)).toReal) a b := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_riemannianEDistOf_toReal_of_abs_ricciTensor_le
    S hS hreg hric x y hx hy
  have hLu : LipschitzOnWith L
      (fun u => (riemannianEDistOf (S.base.metric (T - u)) (x u) (y u)).toReal) (uIcc a b) := by
    simpa only [uIcc_of_le hab] using hL
  exact hLu.absolutelyContinuousOnInterval

theorem absolutelyContinuousOnInterval_riemannianEDistOf_toReal_of_normSq0S_rm04_le
    [PreconnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T a b K : ℝ} (hab : a ≤ b) (hreg : Icc (T - b) (T - a) ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - b) (T - a), ∀ z : M,
      Tensor0SBundle.normSq0S (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x y : ℝ → M) (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 1 x (Icc a b))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ) I 1 y (Icc a b)) :
    AbsolutelyContinuousOnInterval
      (fun u => (riemannianEDistOf (S.base.metric (T - u)) (x u) (y u)).toReal) a b := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hquad := twoTensorQuadBound_of_solutions
    (fun _ : ℕ => S) Set.univ (T - b) (T - a) K (fun _ q hq z _ => hRm q hq z)
  apply absolutelyContinuousOnInterval_riemannianEDistOf_toReal_of_abs_ricciTensor_le
    S hS hab hreg (K := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K) _ x y hx hy
  intro q hq z v
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact hquad.2 0 q hq z (Set.mem_univ z) v

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/Regularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientDistanceRegularity.lean ======
section


noncomputable section

open Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) ancientTimeInterval)

local instance movingDistanceTopology : TopologicalSpace F.M := F.topology
local instance movingDistanceCharted : ChartedSpace H F.M := F.charted
local instance movingDistanceSmooth : IsManifold I ∞ F.M := F.smooth
local instance movingDistanceT2 : T2Space F.M := F.t2
local instance movingDistanceSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem IsAncientKappaSolution.absolutelyContinuousOnInterval_moving_distance
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x y : ℝ → F.M)
    (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 1 x (Icc a b))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ) I 1 y (Icc a b)) :
    AbsolutelyContinuousOnInterval
      (fun t => (riemannianEDistOf (F.S.base.metric (-t)) (x t) (y t)).toReal) a b := by
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨K, hK⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  have hreg : Icc ((0 : ℝ) - b) (0 - a) ⊆ ancientTimeInterval.regular := by
    intro t ht
    simpa only [ancientTimeInterval_regular, mem_Iio] using ht.2.trans_lt (by linarith : 0 - a < 0)
  have hRm (t : ℝ) (ht : t ∈ Icc ((0 : ℝ) - b) (0 - a)) (z : F.M) :
      Tensor0SBundle.normSq0S (F.S.base.metric t) z 4 (F.S.base.rm04 t z) ≤ K :=
    hK t (ancientTimeInterval.regular_subset (hreg ht)) z
  simpa only [zero_sub] using
    absolutelyContinuousOnInterval_riemannianEDistOf_toReal_of_normSq0S_rm04_le
      F.S F.isSolution hab hreg hRm x y hx hy

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientDistanceRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientDistanceContinuity.lean ======
section


noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped ENNReal Manifold ContDiff Topology Bundle

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData (I := I) ancientTimeInterval)

local instance terminalDistanceTopology : TopologicalSpace F.M := F.topology
local instance terminalDistanceCharted : ChartedSpace H F.M := F.charted
local instance terminalDistanceSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalDistanceT2 : T2Space F.M := F.t2

theorem continuousWithinAt_moving_distance_zero
    (x y : ℝ → F.M) (hx : ContinuousAt x 0) (hy : ContinuousAt y 0)
    (hxy : x 0 = y 0) :
    ContinuousWithinAt
      (fun t => (riemannianEDistOf (F.S.base.metric (-t)) (x t) (y t)).toReal)
      (Ici 0) 0 := by
  let g : ℝ → SmoothRiemannianMetric I F.M := fun t => F.S.base.metric (-|t|)
  have hquad : Continuous (metricTimeBundleQuad g (univ : Set ℝ)) := by
    have hb := metricTimeBundleQuad_cont_of_metricFamilySmoothOn
      F.S.family.metric F.isSolution.smoothMetric (Subset.refl ancientTimeInterval.carrier)
    let f : {t : ℝ // t ∈ (univ : Set ℝ)} × TangentBundle I F.M →
        ancientTimeInterval.carrier × TangentBundle I F.M :=
      fun q => (⟨-|q.1.1|, by
        rw [ancientTimeInterval_carrier]
        exact neg_nonpos.mpr (abs_nonneg (q.1.1 : ℝ))⟩, q.2)
    have hf : Continuous f := by
      apply Continuous.prodMk _ continuous_snd
      apply Continuous.subtype_mk
      exact (continuous_abs.comp (continuous_subtype_val.comp continuous_fst)).neg
    exact hb.comp hf
  let p := x 0
  have hx0 : Tendsto (fun t : ℝ => riemannianEDistOf (g t) p (x t)) (𝓝 0) (𝓝 0) := by
    have hh := (continuousAt_riemannianEDistOf_center g (Filter.univ_mem) hquad p).tendsto.comp
      (continuousAt_id.prodMk hx).tendsto
    simpa only [p, Function.comp_def, id_eq, riemannianEDistOf_self] using hh
  have hy0 : Tendsto (fun t : ℝ => riemannianEDistOf (g t) p (y t)) (𝓝 0) (𝓝 0) := by
    have hpair : Tendsto (fun t : ℝ => (t, y t)) (𝓝 0) (𝓝 (0, p)) := by
      simpa only [id_eq, p, hxy] using (continuousAt_id.prodMk hy).tendsto
    have hh := (continuousAt_riemannianEDistOf_center g (Filter.univ_mem) hquad p).tendsto.comp hpair
    simpa only [Function.comp_def, riemannianEDistOf_self] using hh
  have hsum : Tendsto (fun t : ℝ => riemannianEDistOf (g t) p (x t) +
      riemannianEDistOf (g t) p (y t)) (𝓝 0) (𝓝 0) := by simpa using hx0.add hy0
  have hed : Tendsto (fun t : ℝ => riemannianEDistOf (g t) (x t) (y t)) (𝓝 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le)
    intro t
    simpa only [riemannianEDistOf_comm (g t) (x t) p] using
      riemannianEDistOf_triangle (g t) (x t) p (y t)
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed
  change Tendsto _ (𝓝[Ici 0] 0) _
  simp only [neg_zero, hxy, riemannianEDistOf_self, ENNReal.toReal_zero]
  apply (hreal.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_def, g, abs_of_nonneg (mem_Ici.mp ht)]

theorem continuousOn_moving_distance_from_common_initial_point
    [I.Boundaryless] {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (x y : ℝ → F.M)
    (hx0 : ContinuousAt x 0) (hy0 : ContinuousAt y 0) (hxy : x 0 = y 0)
    (hx : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 x s)
    (hy : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 y s) :
    ContinuousOn
      (fun t => (riemannianEDistOf (F.S.base.metric (-t)) (x t) (y t)).toReal)
      (Icc 0 tau) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    exact (continuousWithinAt_moving_distance_zero F x y hx0 hy0 hxy).mono Icc_subset_Ici_self
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hhalf : 0 < t / 2 := half_pos htpos
  have hhalf_le : t / 2 ≤ tau := (half_le_self htpos.le).trans ht.2
  have hac := KappaSolutions.IsAncientKappaSolution.absolutelyContinuousOnInterval_moving_distance
    F hF hhalf hhalf_le x y
    (fun s hs => (hx s ⟨hhalf.trans_le hs.1, hs.2⟩).contMDiffWithinAt)
    (fun s hs => (hy s ⟨hhalf.trans_le hs.1, hs.2⟩).contMDiffWithinAt)
  have hc := hac.continuousOn t (by simpa only [uIcc_of_le hhalf_le] using
    (show t ∈ Icc (t / 2) tau from ⟨half_le_self htpos.le, ht.2⟩))
  apply hc.mono_of_mem_nhdsWithin
  rw [uIcc_of_le hhalf_le]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (half_lt_self htpos))]
    with s hs hsleft
  exact ⟨hsleft, hs.2⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientDistanceContinuity.lean ======
