-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabMetricCoefficientLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRicciCoefficientLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardExtension
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.MetricRicciDifference
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Flat

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabMetricCoefficientLimit.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

def mappedMetricQuadratic (L : StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (x : L.space.M) (v : TangentSpace I3 x) (i : ℕ) (t : ℝ) : ℝ :=
  ((X.term (L.subseq (k i))).S.base.metric t).inner
    (L.maps.partialDiffeomorph (k i) x)
    (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)
    (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)

private theorem mappedMetricQuadratic_continuousOn
    (L : StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    {delta a b : ℝ} (hle : delta ≤ depthBound)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace I3 x) (i : ℕ) :
    ContinuousOn (mappedMetricQuadratic L k x v i) (Set.Icc a b) := by
  exact ((X.term (L.subseq (k i))).isSolution.smoothMetric.coeff_cont _ _ _).mono
    (hsub.trans (L.window_subset_carrier hle _))

private theorem symmetricBilin_polarization {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, add_apply, hB w v]
  ring

private theorem slabComparison_quadratic_bound
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace I3 x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc a b, (g t).inner x v v ≤ C := by
  obtain ⟨i, ⟨P⟩⟩ :=
    (hcomp {x} isCompact_singleton a b hab hsub 0 (1 / 2) (by norm_num)).exists
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (mappedMetricQuadratic_continuousOn L k hle hsub x v i)
  refine ⟨2 * (|C| + 1), by positivity, ?_⟩
  intro t ht
  have heq := P.pullback_eq t x (Set.mem_singleton x) (fun _ => v)
  change P.pullback t x (fun _ => v) = mappedMetricQuadratic L k x v i t at heq
  have hlo := (P.equivalence t ht x (Set.mem_singleton x) v).1
  rw [heq] at hlo
  have hupper : mappedMetricQuadratic L k x v i t ≤ C :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC t ht)
  nlinarith [le_abs_self C]

theorem slabComparison_metricQuadratic_tendstoUniformlyOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace I3 x) :
    TendstoUniformlyOn (mappedMetricQuadratic L k x v)
      (fun t => (g t).inner x v v) atTop (Set.Icc a b) := by
  obtain ⟨C, hCpos, hC⟩ := slabComparison_quadratic_bound L hle hcomp hab hsub x v
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  let eps : ℝ := eta / (2 * C)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hmul : eps * (2 * C) = eta := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hcomp {x} isCompact_singleton a b hab hsub 0 eps heps] with i hi
  obtain ⟨P⟩ := hi
  intro t ht
  have heq := P.pullback_eq t x (Set.mem_singleton x) (fun _ => v)
  change P.pullback t x (fun _ => v) = mappedMetricQuadratic L k x v i t at heq
  obtain ⟨hlo, hhi⟩ := P.equivalence t ht x (Set.mem_singleton x) v
  rw [heq] at hlo hhi
  have hbound := mul_le_mul_of_nonneg_left (hC t ht) heps.le
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem slabComparison_metricCoeff_tendsto
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace I3 x) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Tendsto (fun i => ((X.term (L.subseq (k i))).S.base.metric t).inner
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x w))
      atTop (𝓝 ((g t).inner x v w)) := by
  have hquad (u : TangentSpace I3 x) :=
    (slabComparison_metricQuadratic_tendstoUniformlyOn L hle hcomp hab hsub x u).tendsto_at ht
  have hpolar (i : ℕ) : ((X.term (L.subseq (k i))).S.base.metric t).inner
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x w) =
        (mappedMetricQuadratic L k x (v + w) i t - mappedMetricQuadratic L k x v i t -
          mappedMetricQuadratic L k x w i t) / 2 := by
    let F := mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x
    let B := ((X.term (L.subseq (k i))).S.base.metric t).inner
      (L.maps.partialDiffeomorph (k i) x)
    change B (F v) (F w) = (B (F (v + w)) (F (v + w)) - B (F v) (F v) -
      B (F w) (F w)) / 2
    rw [F.map_add]
    exact symmetricBilin_polarization B
      (((X.term (L.subseq (k i))).S.base.metric t).symm (L.maps.partialDiffeomorph (k i) x))
      (F v) (F w)
  have hlimit := symmetricBilin_polarization ((g t).inner x) ((g t).symm x) v w
  have h := (((hquad (v + w)).sub (hquad v)).sub (hquad w)).div_const 2
  simpa only [← hpolar, ← hlimit] using h

theorem slabComparison_metricCoeff_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    ContinuousOn (fun t => (g t).inner x v w) (Set.Icc a b) := by
  have hquad (u : TangentSpace I3 x) :
      ContinuousOn (fun t => (g t).inner x u u) (Set.Icc a b) :=
    (slabComparison_metricQuadratic_tendstoUniformlyOn L hle hcomp hab hsub x u).continuousOn
      (Filter.Eventually.of_forall (mappedMetricQuadratic_continuousOn L k hle hsub x u)).frequently
  exact (((hquad (v + w)).sub (hquad v)).sub (hquad w)).div_const 2 |>.congr
    (fun t _ => symmetricBilin_polarization ((g t).inner x) ((g t).symm x) v w)

theorem IsSlabLimit.metricCoeff_continuousOn
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    ContinuousOn (fun t => (g t).inner x v w) (Set.Icc (-delta) 0) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metricCoeff_continuousOn L hle hcomp
    (by linarith) Set.Subset.rfl x v w

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabMetricCoefficientLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRicciCoefficientLimit.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)
open scoped _root_.Manifold ContDiff

universe u

section OpenComparison

variable {N M : Type u}
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace N] in
private theorem slabOpenPullback_ricci
    (F : PartialDiffeomorph I3 I3 N M ∞)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (g : SmoothRiemannianMetric I3 M) (y : U) (v w : TangentSpace I3 y) :
    ricciTensor (I := I3) (openPullbackMetric F U hU g) y v w =
      ricciTensor (I := I3) g (F (y : N))
        (mfderiv I3 I3 F (y : N) v) (mfderiv I3 I3 F (y : N) w) := by
  let V : TopologicalSpace.Opens M := ⟨F '' (U : Set N), image_opens_isOpen F hU⟩
  let : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I3 V.isOpen)
  rw [openPullbackMetric, CheegerGromovCompactness.ricciTensor_pullback]
  erw [DifferentialGeometry.CheegerGromovCompactness.ricciTensor_restrictOpen g V (PartialDiffeomorph.toOpensDiffeo F hU y),
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
    PartialDiffeomorph.mfderiv_toOpensDiffeo F hU y v,
    PartialDiffeomorph.mfderiv_toOpensDiffeo F hU y w]
  rfl

theorem MetricComparisonOn.ricciQuadratic_sub_le
    {h : ℝ → SmoothRiemannianMetric I3 N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : PartialDiffeomorph I3 I3 N M ∞} {K : Set N} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (P : MetricComparisonOn h g F K times order eps)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (hUK : (U : Set N) ⊆ K) (horder : 2 ≤ order)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hsmall : (Module.finrank ℝ ThreeSpace : ℝ) * eps ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ times) (y : U) (v : TangentSpace I3 y) :
    |ricciTensor (I := I3) (g s) (F (y : N))
        (mfderiv I3 I3 F (y : N) v) (mfderiv I3 I3 F (y : N) v) -
      ricciTensor (I := I3) (h s) (y : N) v v| ≤
      (Module.finrank ℝ ThreeSpace : ℝ) * (432 * eps) * (h s).inner (y : N) v v := by
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  have hjet (a : ℕ) (ha : a ≤ 2) :
      metricDerivNorm (I := I3) a (openPullbackMetric F U hU (g s))
        ((h s).restrictOpen U) ((h s).restrictOpen U) y ≤ eps := by
    rw [P.openPullback_metricDerivNorm U hU hUK]
    exact P.close a 0 (by omega) s hs (y : N) (hUK y.2)
  have hb := KappaSolutions.metricRicci_difference_le_relative_two_jets
    ((h s).restrictOpen U) (openPullbackMetric F U hU (g s)) y heps heps1 hsmall hjet v
  have hp := slabOpenPullback_ricci F U hU (g s) y v v
  have hr := DifferentialGeometry.CheegerGromovCompactness.ricciTensor_restrictOpen (h s) U y v v
  erw [mfderiv_subtype_val_apply] at hr
  have herror := congrArg₂ (fun r q : ℝ => |r - q|) hp hr
  exact (le_of_eq herror.symm).trans hb

end OpenComparison

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {depthBound : ℝ}

def mappedRicciCoefficient (L : StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (x : L.space.M) (v w : TangentSpace I3 x) (i : ℕ) (t : ℝ) : ℝ :=
  ricciTensor (I := I3) ((X.term (L.subseq (k i))).S.base.metric t)
    (L.maps.partialDiffeomorph (k i) x)
    (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x v)
    (mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x w)

theorem slabComparison_ricciQuadratic_tendstoUniformlyOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace I3 x) :
    TendstoUniformlyOn (mappedRicciCoefficient L k x v v)
      (fun t => ricciTensor (I := I3) (g t) x v v) atTop (Set.Icc a b) := by
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (slabComparison_metricCoeff_continuousOn L hle hcomp hab hsub x v v)
  let C : ℝ := |C0| + 1
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hC (t : ℝ) (ht : t ∈ Set.Icc a b) : (g t).inner x v v ≤ C := by
    have hc := hC0 t ht
    rw [Real.norm_eq_abs] at hc
    exact (le_abs_self _).trans (hc.trans (by dsimp only [C]; linarith [le_abs_self C0]))
  obtain ⟨n, hn⟩ := L.maps.source_subset (K := {x}) isCompact_singleton
  let U := sourceOpen (L.maps.partialDiffeomorph n)
  have hx : x ∈ U := hn n le_rfl (Set.mem_singleton x)
  let K : Set L.space.M := closure (L.maps.partialDiffeomorph n).source
  have hK : IsCompact K := L.precompact n
  have hUK : (U : Set L.space.M) ⊆ K := subset_closure
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  let d : ℝ := Module.finrank ℝ ThreeSpace
  let A : ℝ := d * 432 * C
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  let eps : ℝ := min 1 (min (1 / (2 * (d + 1))) (eta / (A + 1)))
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heps1 : eps ≤ 1 := min_le_left _ _
  have hsmall : d * eps ≤ 1 / 2 := by
    have ht : eps ≤ 1 / (2 * (d + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (d + 1))).mp ht
    nlinarith [heps.le]
  have hAe : A * eps < eta := by
    have ht : eps ≤ eta / (A + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < A + 1)).mp ht
    nlinarith
  filter_upwards [hcomp K hK a b hab hsub 2 eps heps,
    Filter.eventually_ge_atTop m] with i hi hmi
  obtain ⟨P⟩ := hi
  have hU : (U : Set L.space.M) ⊆ (L.maps.partialDiffeomorph (k i)).source :=
    hUK.trans (hm (k i) (hmi.trans (StrictMono.le_apply hk)))
  intro t ht
  have hb := P.ricciQuadratic_sub_le U hU hUK le_rfl heps.le heps1 hsmall ht ⟨x, hx⟩ v
  change |mappedRicciCoefficient L k x v v i t - ricciTensor (I := I3) (g t) x v v| ≤
    d * (432 * eps) * (g t).inner x v v at hb
  have hscale : d * (432 * eps) * (g t).inner x v v ≤ A * eps := by
    calc
      _ ≤ d * (432 * eps) * C :=
        mul_le_mul_of_nonneg_left (hC t ht) (by positivity)
      _ = _ := by dsimp only [A]; ring
  rw [dist_comm, Real.dist_eq]
  exact hb.trans_lt (hscale.trans_lt hAe)

private theorem slabRicci_polarization {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, add_apply, hB w v]
  ring

private theorem mappedRicciCoefficient_polarization
    (L : StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (x : L.space.M) (v w : TangentSpace I3 x) (i : ℕ) (t : ℝ) :
    mappedRicciCoefficient L k x v w i t =
      (mappedRicciCoefficient L k x (v + w) (v + w) i t -
        mappedRicciCoefficient L k x v v i t - mappedRicciCoefficient L k x w w i t) / 2 := by
  let F := mfderiv I3 I3 (L.maps.partialDiffeomorph (k i)) x
  let B := ricciTensor (I := I3) ((X.term (L.subseq (k i))).S.base.metric t)
    (L.maps.partialDiffeomorph (k i) x)
  change B (F v) (F w) = (B (F (v + w)) (F (v + w)) - B (F v) (F v) -
    B (F w) (F w)) / 2
  rw [F.map_add]
  exact slabRicci_polarization B (ricciTensor_symm _ _) (F v) (F w)

theorem slabComparison_ricciCoeff_tendstoUniformlyOn
    (L : StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace I3 x) :
    TendstoUniformlyOn (mappedRicciCoefficient L k x v w)
      (fun t => ricciTensor (I := I3) (g t) x v w) atTop (Set.Icc a b) := by
  have hquad (u : TangentSpace I3 x) := Metric.tendstoUniformlyOn_iff.mp
    (slabComparison_ricciQuadratic_tendstoUniformlyOn L hle hk hcomp hab hsub x u)
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  have he : 0 < eta / 2 := by positivity
  filter_upwards [hquad (v + w) (eta / 2) he, hquad v (eta / 2) he,
    hquad w (eta / 2) he] with i hsum hv hw
  intro t ht
  have hsum' := hsum t ht
  have hv' := hv t ht
  have hw' := hw t ht
  rw [Real.dist_eq] at hsum' hv' hw' ⊢
  rw [mappedRicciCoefficient_polarization,
    slabRicci_polarization (ricciTensor (I := I3) (g t) x) (ricciTensor_symm _ _) v w]
  obtain ⟨hsl, hsu⟩ := abs_lt.mp hsum'
  obtain ⟨hvl, hvu⟩ := abs_lt.mp hv'
  obtain ⟨hwl, hwu⟩ := abs_lt.mp hw'
  apply abs_lt.mpr
  constructor <;> linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Filter Set DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology (ThreeSpace)
open scoped _root_.Manifold ContDiff

universe u

section Pullback

variable {N M : Type u}
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M]

private theorem MetricComparisonOn.metricDerivNorm_eq_jet_of_pullback_inner
    {h : ℝ → SmoothRiemannianMetric I3 N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : PartialDiffeomorph I3 I3 N M ∞} {K : Set N} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (P : MetricComparisonOn h g F K times order eps)
    (W : TopologicalSpace.Opens N) (hW : (W : Set N) ⊆ F.source)
    (s : ℝ) (A : SmoothRiemannianMetric I3 W)
    (hA : ∀ (z : W) (v w : TangentSpace I3 z),
      A.inner z v w = (g s).inner (F (z : N))
        (mfderiv I3 I3 F (z : N) v) (mfderiv I3 I3 F (z : N) w))
    (U : TopologicalSpace.Opens N) (hUW : U ≤ W) (hUK : (U : Set N) ⊆ K)
    (a : ℕ) (y : U) :
    metricDerivNorm (I := I3) a A ((h s).restrictOpen W) ((h s).restrictOpen W)
        (TopologicalSpace.Opens.inclusion hUW y) =
      tensor02CovDerivNormWith (I := I3) a (P.jet 0 s) (h s) (h s) (y : N) := by
  let _ : SigmaCompactSpace W :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I3 W.isOpen)
  have hU : (U : Set N) ⊆ F.source := fun _ hx => hW (hUW hx)
  have hrestrict : A.restrictOpenOfSubset hUW = openPullbackMetric F U hU (g s) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [SmoothRiemannianMetric.restrictSubset_inner, openPullbackMetric_inner]
    exact hA (TopologicalSpace.Opens.inclusion hUW z) v w
  have hnorm := metricDerivNorm_flat (I := I3) hUW A
    ((h s).restrictOpen W) ((h s).restrictOpen W) a y
  simp only [hrestrict, SmoothRiemannianMetric.restrictOpen_flat] at hnorm
  exact hnorm.symm.trans (P.openPullback_metricDerivNorm U hU hUK s a y)

end Pullback

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}}

def FlowSequence.sliceMaps (X : FlowSequence.{u})
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (g : ℝ → SmoothRiemannianMetric I3 P.M) (t : ℝ) :
    PointedRiemannianConvergenceMaps (X.atTime t) { P with metric := g t } f where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

private theorem exists_slice_convergence_of_comparison
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (g : ℝ → SmoothRiemannianMetric I3 P.M) (t : ℝ)
    (hcomp : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ eps : ℝ, 0 < eps →
      ∀ᶠ i in atTop, Nonempty (MetricComparisonOn g
        (fun s => (X.term (f i)).S.base.metric s) (F.partialDiffeomorph i)
        K (Set.Icc t t) p eps)) :
    ∃ C : MetricConvergenceData (X.sliceMaps F g t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData (X.sliceMaps F g t) i := by
  let Ft : PointedRiemannianConvergenceMaps (X.atTime t) { P with metric := g t } f :=
    X.sliceMaps F g t
  let : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I3
  refine ⟨{ domain := CanonicalMetricCompactness.canonicalSourceData Ft
            converges := ?_ }, fun _ => rfl⟩
  intro K hK p eps heps
  obtain ⟨K', hK', hKU⟩ := exists_compact_superset hK
  let U : TopologicalSpace.Opens P.M := ⟨interior K', isOpen_interior⟩
  have hUK : (U : Set P.M) ⊆ K' := interior_subset
  obtain ⟨m, hm⟩ := F.source_subset hK'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hcomp K' hK' p (eps / 2) (half_pos heps))
  refine ⟨max N m, fun i hi => ?_⟩
  have hmi : m ≤ i := le_trans (le_max_right N m) hi
  let W : TopologicalSpace.Opens P.M :=
    ⟨(F.partialDiffeomorph i).source, (F.partialDiffeomorph i).open_source⟩
  have hUW : U ≤ W := hUK.trans (hm i hmi)
  have hsource : K ⊆ Ft.source i := hKU.trans hUW
  refine ⟨hsource, ?_⟩
  obtain ⟨Q⟩ := hN i (le_trans (le_max_left N m) hi)
  let D : MetricSourceData Ft i := CanonicalMetricCompactness.canonicalSourceData Ft i
  let : TopologicalSpace (MetricSourceDomain Ft i) := D.topology
  let : ChartedSpace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ThreeSpace
      (MetricSourceDomain Ft i) := D.charted
  let : IsManifold I3 ∞ (MetricSourceDomain Ft i) := D.smooth
  let : T2Space (MetricSourceDomain Ft i) := D.t2
  let : SigmaCompactSpace (MetricSourceDomain Ft i) := D.sigmaCompact
  change metricDerivNormSupOn (metricSourceCompactSet Ft i K) p
    D.pullbackMetric D.limitMetric D.referenceMetric < eps
  apply lt_of_le_of_lt
    (metricDerivNormSupOn_le_of_forall (metricSourceCompactSet Ft i K) p
      D.pullbackMetric D.limitMetric D.referenceMetric (eps / 2) (half_pos heps).le ?_)
    (half_lt_self heps)
  intro a ha y hy
  let yu : U := ⟨(y : P.M), hKU hy⟩
  have hA : ∀ (z : W) (v w : TangentSpace I3 z),
      D.pullbackMetric.inner z v w =
        ((X.term (f i)).S.base.metric t).inner
          (F.partialDiffeomorph i (z : P.M))
          (mfderiv I3 I3 (F.partialDiffeomorph i) (z : P.M) v)
          (mfderiv I3 I3 (F.partialDiffeomorph i) (z : P.M) w) := by
    intro z v w
    have hd : mfderiv I3 I3
        (fun y : W => F.partialDiffeomorph i (y : P.M)) z =
        mfderiv I3 I3 (F.partialDiffeomorph i) (z : P.M) :=
      DifferentialGeometry.mfderiv_restrict_open (I := I3) (J := I3)
        (F.partialDiffeomorph i) W z
    have hp := D.pullback_inner z v w
    change D.pullbackMetric.inner z v w =
      ((X.term (f i)).S.base.metric t).inner (F.partialDiffeomorph i (z : P.M))
        (mfderiv I3 I3
          (fun y : W => F.partialDiffeomorph i (y : P.M)) z v)
        (mfderiv I3 I3
          (fun y : W => F.partialDiffeomorph i (y : P.M)) z w) at hp
    rw [hd] at hp
    exact hp
  have hW : (W : Set P.M) ⊆ (F.partialDiffeomorph i).source :=
    Set.Subset.refl _
  have hnorm := MetricComparisonOn.metricDerivNorm_eq_jet_of_pullback_inner
    (N := P.M) (M := (X.term (f i)).M) (h := g)
    (g := fun s => (X.term (f i)).S.base.metric s) (F := F.partialDiffeomorph i)
    Q W hW t D.pullbackMetric hA U hUW hUK a yu
  change metricDerivNorm a D.pullbackMetric D.limitMetric D.referenceMetric y =
    tensor02CovDerivNormWith a (Q.jet 0 t) (g t) (g t) (y : P.M) at hnorm
  rw [hnorm]
  exact Q.close a 0 (by omega) t ⟨le_rfl, le_rfl⟩ (y : P.M) (hUK (hKU hy))

theorem ConvergesOn.exists_canonical_metric_convergence
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    {F : PointedRiemannianConvergenceMaps (X.atTime 0) P f}
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P.M) D}
    (hconv : ConvergesOn F S) {t : ℝ} (ht : t ∈ D.carrier) :
    ∃ C : MetricConvergenceData (X.sliceMaps F S.base.metric t),
      ∀ i, C.domain i =
        CanonicalMetricCompactness.canonicalSourceData (X.sliceMaps F S.base.metric t) i := by
  apply exists_slice_convergence_of_comparison F S.base.metric t
  intro K hK p eps heps
  have hsub : Set.Icc t t ⊆ D.carrier := by
    intro s hs
    have heq : s = t := le_antisymm hs.2 hs.1
    simpa only [heq] using ht
  exact (hconv K hK t t le_rfl hsub p eps heps).mono fun _ hi => hi.2.2

variable {depthBound : ℝ}

def StaticTerminalLimit.sliceMaps (L : StaticTerminalLimit X depthBound)
    (k : ℕ → ℕ) (hk : StrictMono k)
    (g : ℝ → SmoothRiemannianMetric I3 L.space.M) (t : ℝ) :
    PointedRiemannianConvergenceMaps (X.atTime t)
      { L.space with metric := g t } (L.subseq ∘ k) :=
  X.sliceMaps (subsequenceMaps L.maps k hk) g t

theorem slabComparison_exists_canonical_metric_convergence
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {k : ℕ → ℕ}
    (hk : StrictMono k) {g : ℝ → SmoothRiemannianMetric I3 L.space.M}
    (hcomp : SlabComparison L delta k g) {t : ℝ} (ht : t ∈ Set.Icc (-delta) 0) :
    ∃ C : MetricConvergenceData (L.sliceMaps k hk g t),
      ∀ i, C.domain i =
        CanonicalMetricCompactness.canonicalSourceData (L.sliceMaps k hk g t) i := by
  apply exists_slice_convergence_of_comparison (subsequenceMaps L.maps k hk) g t
  intro K hK p eps heps
  have hsub : Set.Icc t t ⊆ Set.Icc (-delta) 0 := by
    intro s hs
    have heq : s = t := le_antisymm hs.2 hs.1
    simpa only [heq] using ht
  exact hcomp K hK t t le_rfl hsub p eps heps

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SlabRicciCoefficientLimit.lean ======
