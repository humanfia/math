-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/OrientedBadPointSelection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BlowupConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelTheorem
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedPinchingLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedNoncollapse
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/OrientedBadPointSelection.lean ======
section


namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

universe u uE uH

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section PerFlow

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] {D : RealTimeInterval}

structure OrientedBadPointSelected (orient : OrientationDatum I) (eps kappa : Real)
    (S : SolutionOn (I := I) (M := M) D)
    (T depth : Real) (xhat : M) (that : Real) (x : M) (t : Real) : Prop where
  bad : ¬ IsOrientedGoodPoint (I := I) orient eps kappa S x t
  scalar_pos : 0 < S.scalar t x
  scalar_ge : S.scalar that xhat ≤ S.scalar t x
  time_le : t ≤ that
  displacement : that - 2 * depth / S.scalar that xhat ≤ t
  time_ge : 1 / 2 ≤ t
  depth_ratio : depth / S.scalar t x ≤ 1 / 4
  window_subset : Set.Icc (t - depth / S.scalar t x) t ⊆ Set.Icc (0 : Real) T
  higher_curvature_good : ∀ (y : M) (s : Real),
    s ∈ Set.Icc (t - depth / S.scalar t x) t → 2 * S.scalar t x ≤ S.scalar s y →
      IsOrientedGoodPoint (I := I) orient eps kappa S y s

theorem OrientedBadPointSelected.higher_curvature_isGoodPoint
    {orient : OrientationDatum I} {eps kappa T depth that t : Real}
    {S : SolutionOn (I := I) (M := M) D} {xhat x : M}
    (h : OrientedBadPointSelected orient eps kappa S T depth xhat that x t)
    {y : M} {s : Real} (hs : s ∈ Set.Icc (t - depth / S.scalar t x) t)
    (hR : 2 * S.scalar t x ≤ S.scalar s y) :
    IsGoodPoint.{u, uE, uH} (I := I) eps kappa S y s :=
  isGoodPoint_of_isOrientedGoodPoint (h.higher_curvature_good y s hs hR)

theorem orientedBadPointSelected_trivial_iff
    {eps kappa T depth that t : Real} {S : SolutionOn (I := I) (M := M) D} {xhat x : M} :
    OrientedBadPointSelected (trivialOrientationDatum I) eps kappa S T depth xhat that x t ↔
      BadPointSelected (I := I) eps kappa S T depth xhat that x t := by
  constructor
  · intro h
    exact ⟨fun hg => h.bad (isOrientedGoodPoint_trivialOrientationDatum_iff.2 hg),
      h.scalar_pos, h.scalar_ge, h.time_le, h.displacement, h.time_ge, h.depth_ratio,
      h.window_subset, fun y s hs hR => h.higher_curvature_isGoodPoint hs hR⟩
  · intro h
    exact ⟨fun hg => h.bad (isOrientedGoodPoint_trivialOrientationDatum_iff.1 hg),
      h.scalar_pos, h.scalar_ge, h.time_le, h.displacement, h.time_ge, h.depth_ratio,
      h.window_subset, fun y s hs hR =>
        isOrientedGoodPoint_trivialOrientationDatum_iff.2 (h.higher_curvature_good y s hs hR)⟩

private theorem exists_orientedBadPoint_of_floor_weight
    {orient : OrientationDatum I} {S : SolutionOn (I := I) (M := M) D}
    {eps kappa T K depth : Real} (hdepth : 0 ≤ depth)
    (hK : ∀ (y : M) (s : Real), s ∈ Set.Icc (0 : Real) T → S.scalar s y ≤ K) :
    ∀ (n : ℕ) (y : M) (s : Real), ⌊K / S.scalar s y⌋₊ = n →
      (¬ IsOrientedGoodPoint (I := I) orient eps kappa S y s) →
      0 < S.scalar s y → s ≤ T → 0 ≤ s - 2 * depth / S.scalar s y →
      ∃ (x : M) (t : Real),
        (¬ IsOrientedGoodPoint (I := I) orient eps kappa S x t) ∧ 0 < S.scalar t x ∧
          S.scalar s y ≤ S.scalar t x ∧ t ≤ s ∧
          s - 2 * depth / S.scalar s y ≤ t - depth / S.scalar t x ∧
          ∀ (y' : M) (s' : Real), s' ∈ Set.Icc (t - depth / S.scalar t x) t →
            2 * S.scalar t x ≤ S.scalar s' y' →
              IsOrientedGoodPoint (I := I) orient eps kappa S y' s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y s hn hbad hR hsT hs0
  have hnn : (0 : Real) ≤ depth / S.scalar s y := div_nonneg hdepth hR.le
  have hdouble : 2 * depth / S.scalar s y = 2 * (depth / S.scalar s y) := by ring
  by_cases hex : ∃ (y' : M) (s' : Real), s' ∈ Set.Icc (s - depth / S.scalar s y) s ∧
      2 * S.scalar s y ≤ S.scalar s' y' ∧
      ¬ IsOrientedGoodPoint (I := I) orient eps kappa S y' s'
  · obtain ⟨y', s', hs'mem, hR2, hbad'⟩ := hex
    have hR' : 0 < S.scalar s' y' := lt_of_lt_of_le (by linarith) hR2
    have hnn' : (0 : Real) ≤ 2 * depth / S.scalar s' y' :=
      div_nonneg (by linarith) hR'.le
    have hhalf : 2 * depth / S.scalar s' y' ≤ depth / S.scalar s y := by
      have h1 : 2 * depth / S.scalar s' y' ≤ 2 * depth / (2 * S.scalar s y) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hR2
      have h2 : 2 * depth / (2 * S.scalar s y) = depth / S.scalar s y :=
        mul_div_mul_left depth (S.scalar s y) (by norm_num : (2 : Real) ≠ 0)
      rw [h2] at h1
      exact h1
    have hchain : s - 2 * depth / S.scalar s y ≤ s' - 2 * depth / S.scalar s' y' := by
      have h1 : s - depth / S.scalar s y ≤ s' := hs'mem.1
      linarith
    have hs'0 : 0 ≤ s' - 2 * depth / S.scalar s' y' := le_trans hs0 hchain
    have hs'T : s' ≤ T := le_trans hs'mem.2 hsT
    have hKbound : S.scalar s' y' ≤ K := hK y' s' ⟨by linarith, hs'T⟩
    have hlt : ⌊K / S.scalar s' y'⌋₊ < ⌊K / S.scalar s y⌋₊ :=
      floor_div_lt_floor_div_of_two_mul_le hR hR2 hKbound
    rw [hn] at hlt
    obtain ⟨x, t, hbadx, hRx, hRle, htle, hwin, hgood⟩ :=
      ih _ hlt y' s' rfl hbad' hR' hs'T hs'0
    exact ⟨x, t, hbadx, hRx, by linarith, le_trans htle hs'mem.2, by linarith, hgood⟩
  · refine ⟨y, s, hbad, hR, le_rfl, le_rfl, by linarith, ?_⟩
    intro y' s' hs' hRy'
    by_contra hcon
    exact hex ⟨y', s', hs', hRy', hcon⟩

theorem exists_orientedBadPointSelected
    {orient : OrientationDatum I} {S : SolutionOn (I := I) (M := M) D}
    {eps kappa T K depth : Real} (hdepth : 0 ≤ depth)
    (hK : ∀ (y : M) (s : Real), s ∈ Set.Icc (0 : Real) T → S.scalar s y ≤ K)
    {xhat : M} {that : Real} (hthat : 1 ≤ that) (hthatT : that ≤ T)
    (hQhat : 0 < S.scalar that xhat) (hdepthQ : depth ≤ S.scalar that xhat / 4)
    (hbad : ¬ IsOrientedGoodPoint (I := I) orient eps kappa S xhat that) :
    ∃ (x : M) (t : Real),
      OrientedBadPointSelected orient eps kappa S T depth xhat that x t := by
  have hhalf : 2 * depth / S.scalar that xhat ≤ 1 / 2 := by
    rw [div_le_iff₀ hQhat]
    linarith
  have hs0 : 0 ≤ that - 2 * depth / S.scalar that xhat := by linarith
  obtain ⟨x, t, hbadx, hRx, hRle, htle, hwin, hgood⟩ :=
    exists_orientedBadPoint_of_floor_weight (I := I) (S := S) (orient := orient)
      (eps := eps) (kappa := kappa) (T := T) (K := K)
      hdepth hK _ xhat that rfl hbad hQhat hthatT hs0
  have hdepthRx : 0 ≤ depth / S.scalar t x := div_nonneg hdepth hRx.le
  have hratio : depth / S.scalar t x ≤ 1 / 4 := by
    have h1 : depth / S.scalar t x ≤ depth / S.scalar that xhat :=
      div_le_div_of_nonneg_left hdepth hQhat hRle
    have h2 : depth / S.scalar that xhat ≤ 1 / 4 := by
      rw [div_le_iff₀ hQhat]
      linarith
    linarith
  exact ⟨x, t,
    { bad := hbadx
      scalar_pos := hRx
      scalar_ge := hRle
      time_le := htle
      displacement := by linarith
      time_ge := by linarith
      depth_ratio := hratio
      window_subset := Set.Icc_subset_Icc (by linarith) (le_trans htle hthatT)
      higher_curvature_good := hgood }⟩

end PerFlow

theorem eventually_exists_orientedBadPointSelected
    {Mi : ℕ → Type u} [∀ i, TopologicalSpace (Mi i)] [∀ i, ChartedSpace H (Mi i)]
    [∀ i, IsManifold I ∞ (Mi i)] [∀ i, IsManifold I 1 (Mi i)]
    {Di : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := I) (M := Mi i) (Di i)}
    {orient : OrientationDatum I} {eps kappa : Real} {T K : ℕ → Real}
    (hK : ∀ (i : ℕ) (y : Mi i) (s : Real),
      s ∈ Set.Icc (0 : Real) (T i) → (S i).scalar s y ≤ K i)
    {xhat : ∀ i, Mi i} {that : ℕ → Real}
    (hthat : ∀ i, 1 ≤ that i) (hthatT : ∀ i, that i ≤ T i)
    (hbad : ∀ i, ¬ IsOrientedGoodPoint (I := I) orient eps kappa (S i) (xhat i) (that i))
    (hQhat : Filter.Tendsto (fun i => (S i).scalar (that i) (xhat i))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i => selectionDepth ((S i).scalar (that i) (xhat i)))
        Filter.atTop Filter.atTop ∧
      ∀ᶠ i in Filter.atTop, ∃ (x : Mi i) (t : Real),
        OrientedBadPointSelected orient eps kappa (S i) (T i)
          (selectionDepth ((S i).scalar (that i) (xhat i))) (xhat i) (that i) x t := by
  refine ⟨tendsto_selectionDepth hQhat, ?_⟩
  filter_upwards [hQhat.eventually_gt_atTop 0] with i hi
  exact exists_orientedBadPointSelected (I := I) (selectionDepth_nonneg hi.le) (hK i)
    (hthat i) (hthatT i) hi (selectionDepth_le_div_four _) (hbad i)

end

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/OrientedBadPointSelection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BlowupConvergence.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


structure FlowSequence where
  interval : ℕ → RealTimeInterval
  term : ∀ i, PointedFlowData.{u, 0, 0} I3 (interval i)

def modelNoncollapseFactor : ℝ := 250 * 30 ^ 3

theorem modelNoncollapseFactor_pos : 0 < modelNoncollapseFactor := by
  unfold modelNoncollapseFactor
  norm_num

def FlowSequence.atTime (X : FlowSequence.{u}) (t : ℝ) : PointedRiemannianSeq I3 :=
  ⟨fun i => (X.term i).atTime t⟩

structure NormalizedSequence (eps kappa sigma : ℝ) (Phi : ℝ → ℝ)
    extends FlowSequence.{u} where
  depth : ℕ → ℝ
  scale : ℕ → ℝ
  depth_pos : ∀ i, 0 < depth i
  depth_buffer : ∀ i, modelDepth eps ≤ depth i
  scale_pos : ∀ i, 0 < scale i
  depth_tendsto : Filter.Tendsto depth Filter.atTop Filter.atTop
  scale_tendsto : Filter.Tendsto scale Filter.atTop Filter.atTop
  carrier_eq : ∀ i, (interval i).carrier = Set.Icc (-(2 * depth i)) 0
  regular_eq : ∀ i, (interval i).regular = Set.Ioo (-(2 * depth i)) 0
  connected : ∀ i, ConnectedSpace (term i).M
  orientation : ∀ i, TangentOrientationSection (term i).M
  complete : ∀ i t, t ∈ (interval i).carrier → MetricComplete ((term i).atTime t)
  source_bound : ∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (term i) C
  base_one : ∀ i, PointedFlowScalarAtBase (term i) 1
  noncollapse : ∀ i, ParabolicallyKappaNoncollapsedBelowScale
    (term i).S (modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma)
  pinching : ∀ i, PhiAlmostNonnegative (term i).S (interval i).carrier
    (rescalePinchingFunction (scale i) Phi)
  higher_good : ∀ i t, t ∈ Set.Icc (-depth i) 0 → ∀ x,
    2 ≤ (term i).S.scalar t x → OrientedWitness (term i).S (orientation i) eps kappa x t


def BoundedAtDistance {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∃ C : ℝ, ∀ i, ∀ y,
    metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ rho →
      (X.term i).S.scalar 0 y ≤ C


def TerminalDerivativeBounds {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∀ a : ℕ, ∃ C : ℝ, ∀ i, ∀ y,
    metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ rho →
      curvDerivNorm (I := I3) a ((X.term i).S.base.metric 0) y ≤ C


def MetricSourceCapture {X : PointedRiemannianSeq.{u, 0, 0} I3}
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ i in Filter.atTop,
    riemannianBallOf (I := I3) (X.obj (f i)).metric (X.obj (f i)).basepoint r ⊆
      (F.partialDiffeomorph i) '' (F.partialDiffeomorph i).source


theorem metricSourceCapture_of_metricConvergenceData
    {X : PointedRiemannianSeq.{u, 0, 0} I3}
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    {F : PointedRiemannianConvergenceMaps X P f}
    (C : MetricConvergenceData F)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete P) : MetricSourceCapture F := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  intro r hr
  obtain ⟨_, k₀, hk₀⟩ := KappaSolutions.exists_pointed_inverse_capture_at
    C hreference hcomplete P.basepoint hr.le (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
  intro y hy
  have hclosed : y ∈ riemannianClosedBallOf (X.obj (f k)).metric
      (F.map k P.basepoint) r := by
    have hbase : F.map k P.basepoint = (X.obj (f k)).basepoint := F.basepoint_map k
    rw [hbase]
    change riemannianEDistOf (X.obj (f k)).metric (X.obj (f k)).basepoint y ≤ ENNReal.ofReal r
    change riemannianEDistOf (X.obj (f k)).metric (X.obj (f k)).basepoint y < ENNReal.ofReal r at hy
    exact hy.le
  have ht := (hk₀ k hk y hclosed).1
  exact ⟨(F.partialDiffeomorph k).symm y,
    (F.partialDiffeomorph k).symm.map_source ht,
    (F.partialDiffeomorph k).right_inv ht⟩


def subsequenceMaps {X : PointedRiemannianSeq.{u, 0, 0} I3}
    {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) (k : ℕ → ℕ) (hk : StrictMono k) :
    PointedRiemannianConvergenceMaps X P (f ∘ k) where
  partialDiffeomorph i := F.partialDiffeomorph (k i)
  source_exhausts := F.source_exhausts.comp_subseq hk
  base_mem i := F.base_mem (k i)
  basepoint_map i := F.basepoint_map (k i)


def MetricNoncollapsed (P : PointedRiemannianManifold.{u, 0, 0} I3)
    (kappa : ℝ) (scales : Set ℝ) : Prop :=
  ∀ x : P.M, ∀ r ∈ scales, 0 < r →
    (∀ y ∈ riemannianBallOf (I := I3) P.metric x r,
      r ^ 4 * Tensor0SBundle.normSq0S (I := I3) P.metric y 4 (metricRm04At P.metric y) ≤ 1) →
    ENNReal.ofReal (kappa * r ^ 3) ≤
      riemannianVolumeMeasure I3 P.M P.metric (riemannianBallOf (I := I3) P.metric x r)

theorem noncollapse_passes_to_limit (X : PointedRiemannianSeq.{u, 0, 0} I3)
    (P : PointedRiemannianManifold.{u, 0, 0} I3) (f : ℕ → ℕ) (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (conv : MetricConvergenceData F)
    (canonical_domains : ∀ k,
      conv.domain k = CanonicalMetricCompactness.canonicalSourceData F k)
    (capture : MetricSourceCapture F) (complete : MetricComplete P)
    {kappa : ℝ} (hkappa : 0 < kappa) (radii : ℕ → ℝ)
    (hradii : Filter.Tendsto radii Filter.atTop Filter.atTop)
    (hsource : ∀ i, MetricNoncollapsed (X.obj i) kappa (Set.Ioc 0 (radii i))) :
    MetricNoncollapsed P kappa Set.univ := by
  intro z r _ hr hcurvature
  let _ := capture
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hn : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hconv : ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ ThreeSpace =
      ENNReal.ofReal (kappa * r ^ 3) := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hkappa.le, hn]
  have hreference (k : ℕ) : (conv.domain k).referenceMetric = (conv.domain k).limitMetric := by
    rw [canonical_domains k]
    rfl
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let s : ℕ → ℝ := fun j => r / (1 + epsilon j) ^ 2
  have hepsilon : Filter.Tendsto epsilon Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hone : Filter.Tendsto (fun j => 1 + epsilon j) Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 1)).add hepsilon
  have hs : Filter.Tendsto s Filter.atTop (𝓝 r) := by
    simpa only [s, Pi.div_def, one_pow, div_one] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => r) Filter.atTop (𝓝 r)).div
        (hone.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hreal : Filter.Tendsto (fun j => ENNReal.ofReal (s j)) Filter.atTop
      (𝓝 (ENNReal.ofReal r)) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs
  have hleft := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal kappa)
    (ENNReal.Tendsto.pow (n := Module.finrank ℝ ThreeSpace) hreal)
    (Or.inr ENNReal.ofReal_ne_top)
  have hsqrt : Filter.Tendsto
      (fun j => Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ ThreeSpace))
      Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_pow, Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (hone.pow (Module.finrank ℝ ThreeSpace))
  have hcoef : Filter.Tendsto (fun j => ENNReal.ofReal
      (Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ ThreeSpace)))
      Filter.atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  have hright : Filter.Tendsto (fun j =>
      ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ ThreeSpace)) *
        riemannianVolumeMeasure I3 P.M P.metric (riemannianBallOf P.metric z r))
      Filter.atTop
      (𝓝 (riemannianVolumeMeasure I3 P.M P.metric (riemannianBallOf P.metric z r))) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hcoef (Or.inl one_ne_zero)
  rw [← hconv]
  refine le_of_tendsto_of_tendsto' hleft hright fun j => ?_
  have he : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have h1 : 0 < 1 + epsilon j := by linarith
  have hsj : 0 < s j := div_pos hr (sq_pos_of_pos h1)
  have hbuffer : (1 + epsilon j) * s j < r := by
    calc
      (1 + epsilon j) * s j = r / (1 + epsilon j) := by
        dsimp only [s]
        field_simp [ne_of_gt h1]
      _ < r := (div_lt_self hr (by linarith))
  obtain ⟨kv, hkv⟩ :=
    KappaSolutions.exists_pointed_buffered_ball_volume_le_at
      (I := I3) (X := X) (L := P) (subseq := f) (Φ := F) conv hreference complete z
      hsj he hbuffer he
  obtain ⟨kc, hkc⟩ :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.exists_pointed_ball_curvature_control
      (I := I3) (X := X) (L := P) (subseq := f) (Φ := F) conv canonical_domains complete z
      hsj he hbuffer hcurvature
  obtain ⟨krad, hkrad⟩ := Filter.eventually_atTop.mp
    ((hradii.comp hf.tendsto_atTop).eventually (Filter.eventually_ge_atTop (s j)))
  have hnc := hsource (f (max kv (max kc krad))) (F.map (max kv (max kc krad)) z) (s j)
    ⟨hsj, hkrad (max kv (max kc krad))
      (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    hsj
    (hkc (max kv (max kc krad))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hnc' : ENNReal.ofReal kappa * ENNReal.ofReal (s j) ^ Module.finrank ℝ ThreeSpace ≤
      riemannianVolumeMeasure I3 (X.obj (f (max kv (max kc krad)))).M
        (X.obj (f (max kv (max kc krad)))).metric
        (riemannianBallOf (X.obj (f (max kv (max kc krad)))).metric
          (F.map (max kv (max kc krad)) z) (s j)) := by
    rw [← ENNReal.ofReal_pow hsj.le, ← ENNReal.ofReal_mul hkappa.le, hn]
    exact hnc
  exact hnc'.trans (hkv (max kv (max kc krad)) (le_max_left _ _))

theorem blowup_limit_nonnegative {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (hPhi : AdmissiblePinchingFunction Phi)
    (P : PointedRiemannianManifold.{u, 0, 0} I3) (f : ℕ → ℕ) (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) P f)
    (conv : MetricConvergenceData F)
    (canonical_domains : ∀ k,
      conv.domain k = CanonicalMetricCompactness.canonicalSourceData F k) :
    SecLower P.metric 0 Set.univ := by
  let Y : PointedRiemannianSeq.{u, 0, 0} I3 := X.toFlowSequence.atTime 0
  have hQ : Filter.Tendsto (fun k => X.scale (f k)) Filter.atTop Filter.atTop :=
    X.scale_tendsto.comp hf.tendsto_atTop
  have hpin : ∀ i (y : (Y.obj i).M),
      curvatureOperatorLowerBoundAt (Y.obj i).metric y
        (metricAlgebraicCurvatureTensorAt (Y.obj i).metric y)
        (rescalePinchingFunction (X.scale i) Phi (metricScalarAt (Y.obj i).metric y)) := by
    intro i y
    have h0 : (0:ℝ) ∈ (X.interval i).carrier := by
      rw [X.carrier_eq i]
      exact ⟨by linarith [X.depth_pos i], le_rfl⟩
    have h := X.pinching i 0 h0 y
    have hval : ((X.term i).S.base.rm04 (0:ℝ)) y =
        metricRm04At ((X.term i).S.base.metric 0) y := by
      simp only [SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term i).S.scalar (0:ℝ) y =
        metricScalarAt ((X.term i).S.base.metric 0) y := by
      simp only [SolutionOn.scalar, SolutionFamily.scalar]
    simp only [Y, FlowSequence.atTime, PointedFlowData.atTime, SolutionOn.family_metric]
    refine fun n c v w => ?_
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hmain := sectional_nonnegative_of_pointed_admissible_pinching
    (X := Y) (L := P) (F := F)
    conv canonical_domains hPhi X.scale (fun i => X.scale_pos i) hQ hpin
  intro x _ v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using hmain x v w

structure TerminalLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  space : PointedRiemannianManifold.{u, 0, 0} I3
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  maps : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) space subseq
  converges : MetricConvergenceData maps
  canonical_domains : ∀ k,
    converges.domain k = CanonicalMetricCompactness.canonicalSourceData maps k
  capture : MetricSourceCapture maps
  precompact : ∀ i, IsCompact (closure (maps.partialDiffeomorph i).source)
  connected_domains : ∀ i, IsConnected (maps.partialDiffeomorph i).source
  nested : ∀ i, closure (maps.partialDiffeomorph i).source ⊆
    (maps.partialDiffeomorph (i + 1)).source
  connected : ConnectedSpace space.M
  orientation : TangentOrientationSection space.M
  orientation_preserved : ∀ i y, y ∈ (maps.partialDiffeomorph i).source →
    ∃ hf : Function.Bijective (mfderiv I3 I3 (maps.partialDiffeomorph i) y),
      PreservesTangentOrientationAt orientation (X.orientation (subseq i))
        (maps.partialDiffeomorph i) y hf
  complete : MetricComplete space
  nonnegative : SecLower space.metric 0 Set.univ
  scalar_one : metricScalarAt space.metric space.basepoint = 1
  scalar_bound : ∃ C : ℝ, ∀ x, metricScalarAt space.metric x ≤ C
  noncollapse : ∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed space kappa' (Set.Ioc 0 1)

def ConvergesOn {X : FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} I3}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := P.M) D) : Prop :=
  ∀ K : Set P.M, IsCompact K → ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
    ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in Filter.atTop,
      Set.Icc a b ⊆ (X.interval (f i)).carrier ∧
      K ⊆ (F.partialDiffeomorph i).source ∧
      Nonempty (MetricComparisonOn (fun s => S.base.metric s)
        (fun s => (X.term (f i)).S.base.metric s) (F.partialDiffeomorph i)
        K (Set.Icc a b) order eps)


structure BackwardExtension {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit X)
    (D : RealTimeInterval) where
  solution : SolutionOn (I := I3) (M := L.space.M) D
  isSolution : IsSolutionOn solution
  terminal : solution.base.metric 0 = L.space.metric
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  convergence : ConvergesOn (subsequenceMaps L.maps subseq strictMono) solution
  complete : ∀ t ∈ D.carrier,
    MetricComplete { L.space with metric := solution.base.metric t }
  nonnegative : ∀ t ∈ D.carrier, SecLower (solution.base.metric t) 0 Set.univ
  compact_time_bound : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
    ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x, FlowMetricBall.rmNormSq solution t x ≤ C

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem metricNoncollapsed_atTime_of_spatiallyKappaNoncollapsedBelowScale
    {D : RealTimeInterval} (F : PointedFlowData.{u, 0, 0} I3 D)
    {kappa radius : ℝ}
    (h : SpatiallyKappaNoncollapsedBelowScale F.S kappa radius)
    {s : ℝ} (hs : s ∈ D.carrier) :
    MetricNoncollapsed (F.atTime s) kappa (Ioc 0 radius) := by
  intro y r hr hrpos hcurv
  let B : FlowMetricBall F.S ⟨s, hs⟩ := ⟨y, r, hrpos⟩
  have hB : B.IsSpatiallyRmControlled := hcurv
  have hvol := (h.2 ⟨s, hs⟩ B hr.2 hB).2
  rw [ENNReal.ofReal_mul' (pow_nonneg hrpos.le 3), ENNReal.ofReal_pow hrpos.le]
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  simp only [hdim, B, FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
    volumeMeasureOn_eq_metric, SolutionOn.family_metric, PointedFlowData.atTime,
    riemannianBallOf] at hvol ⊢
  with_unfolding_all exact hvol

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BlowupConvergence.lean ======
