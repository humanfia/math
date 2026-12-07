-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/MetricSeparatedSubsequence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannDiameter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckEscapingContradiction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckHighCurvature.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Logic.Function.Iterate
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBusemannLevel
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBusemannProper
import Submission.DG.Geometry.Comparison.Soul.SbrBusemannDiameter
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckOutwardSubsequence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckCoreSize
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialPointSelection
import Submission.DG.Geometry.Comparison.Soul.SoulRetraction
import Submission.DG.Geometry.Comparison.Splitting.TwoEndsScalarBound
import Submission.DG.Geometry.Curvature.CurvatureRicciContraction
import Submission.DG.Topology.Manifold.LocallyPathConnected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/MetricSeparatedSubsequence.lean ======
section


set_option autoImplicit false

open Filter Set
open scoped _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

theorem exists_metric_separated_subsequence
    {X : Type*} [MetricSpace X] {x : ℕ → X} (p : X)
    (hescape : Tendsto (fun i => dist p (x i)) atTop atTop)
    (R : ℝ) (hR : 0 < R) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ i j : ℕ, i < j → R < dist (x (phi i)) (x (phi j)) := by
  classical
  have hstep (i : ℕ) : ∃ j : ℕ, i < j ∧ dist p (x i) + R < dist p (x j) := by
    have hevent : ∀ᶠ j in atTop, i < j ∧ dist p (x i) + R < dist p (x j) :=
      (eventually_gt_atTop i).and (hescape.eventually_gt_atTop (dist p (x i) + R))
    exact hevent.exists
  choose next hindex hradial using hstep
  let phi : ℕ → ℕ := fun n => (next^[n]) 0
  have hsucc (n : ℕ) : phi (n + 1) = next (phi n) := Function.iterate_succ_apply' next n 0
  have hphi : StrictMono phi := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hsucc]
    exact hindex (phi n)
  have hrad (n : ℕ) : dist p (x (phi n)) + R < dist p (x (phi (n + 1))) := by
    rw [hsucc]
    exact hradial (phi n)
  have hmono : StrictMono (fun n => dist p (x (phi n))) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hh := hrad n
    linarith
  refine ⟨phi, hphi, ?_⟩
  intro i j hij
  have hle := hmono.monotone (Nat.succ_le_iff.mpr hij)
  have hi := hrad i
  have htriangle := dist_triangle p (x (phi i)) (x (phi j))
  linarith

theorem exists_disjoint_closedBall_subsequence
    {X : Type*} [MetricSpace X] {x : ℕ → X} (p : X)
    (hescape : Tendsto (fun i => dist p (x i)) atTop atTop)
    (r : ℝ) (hr : 0 < r) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      Pairwise (fun i j : ℕ => Disjoint (Metric.closedBall (x (phi i)) r)
        (Metric.closedBall (x (phi j)) r)) := by
  obtain ⟨phi, hphi, hsep⟩ := exists_metric_separated_subsequence p hescape (2 * r) (by positivity)
  refine ⟨phi, hphi, ?_⟩
  intro i j hij
  have hfar : 2 * r < dist (x (phi i)) (x (phi j)) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hsep i j hlt
    · simpa only [dist_comm] using hsep j i hgt
  apply Set.disjoint_left.mpr
  intro q hqi hqj
  have hqi' : dist (x (phi i)) q ≤ r := by
    simpa only [Metric.mem_closedBall, dist_comm] using hqi
  have hqj' : dist q (x (phi j)) ≤ r := hqj
  have htriangle := dist_triangle (x (phi i)) q (x (phi j))
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/MetricSeparatedSubsequence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannDiameter.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

theorem spatialNeckControlEpsilon_lt_inverse_five_pi :
    spatialNeckControlEpsilon < (5 * Real.pi)⁻¹ := by
  have h := one_div_lt_one_div_of_lt (by positivity : 0 < 5 * Real.pi)
    (by linarith [Real.pi_pos] : 5 * Real.pi < 100 * (1 + Real.pi))
  simpa only [spatialNeckControlEpsilon, inv_eq_one_div] using h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [NoncompactSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance neckDiameterC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

namespace SpatialNeckWitness

theorem busemann_level_diameter_and_proper
    {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) :
    11 / 12 * spatialNeckScale h p * Real.pi ≤
      Metric.diam {q : N | busemann c q = busemann c p} ∧
    Metric.diam {q : N | busemann c q = busemann c p} ≤
      11 * Real.pi * spatialNeckScale h p ∧
    IsProperMap (busemann c) ∧ BddBelow (range (busemann c)) ∧
    ∃ q : N, busemann c q = (⨅ x : N, busemann c x) ∧
      ∀ x : N, busemann c q ≤ busemann c x := by
  obtain ⟨W', _hchoice, _hsphere, _hcore, _himage, ⟨D⟩⟩ :=
    W.exists_ordered_compact_end_sides hsec
  have hnonneg := hsec.toNonnegative
  obtain ⟨hlower, hupper⟩ := D.busemann_level_diam_bounds hEnorm hsmall hnonneg hc
  exact ⟨hlower, hupper, D.busemann_isProperMap hEnorm hsmall hnonneg hc,
    D.busemann_bddBelow hEnorm hsmall hnonneg hc,
    D.exists_busemann_minimum hEnorm hsmall hnonneg hc⟩

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannDiameter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardComparison.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {y1 y2 : SpatialNeckSphere}
  {p1 p2 : N} {epsilon : ℝ}
  {W1 : SpatialNeckWitness h y1 p1 epsilon} {W2 : SpatialNeckWitness h y2 p2 epsilon}
  (D1 : SpatialNeckSideData W1) (D2 : SpatialNeckSideData W2)

theorem outer_center_mem_upper (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hcores : Disjoint W1.core W2.core)
    (horder : closure (D1.lower 0) ⊆ D2.lower 0) : p2 ∈ D1.upper (5 * Real.pi) := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W1.epsilon_pos hsmall
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by
    rw [abs_zero]
    linarith [Real.pi_pos]
  have hA : |5 * Real.pi| < epsilon⁻¹ + 1 := by
    rw [abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hp2slice : p2 ∈ W2.embedding '' {z : spatialNeckBuffer epsilon | z.val.2 = 0} :=
    ⟨spatialNeckCentralPoint epsilon W2.epsilon_pos y2, rfl, W2.marked⟩
  have hp2notlower : p2 ∉ D2.lower 0 := by
    intro hp2
    have havoid : p2 ∉ W2.embedding '' {z : spatialNeckBuffer epsilon | z.val.2 = 0} := by
      change p2 ∈ (W2.embedding '' {z : spatialNeckBuffer epsilon | z.val.2 = 0})ᶜ
      rw [← (D2.slice_spec 0 hzero).2.2.2.2.2.1]
      exact Or.inl hp2
    exact havoid hp2slice
  have hp2notzero : p2 ∉ closure (D1.lower 0) := fun hx => hp2notlower (horder hx)
  have hp2core : p2 ∈ W2.core :=
    ⟨spatialNeckCentralPoint epsilon W2.epsilon_pos y2,
      spatialNeckCentralDomain_subset_core epsilon W2.epsilon_pos rfl, W2.marked⟩
  have hp2notcore : p2 ∉ W1.core := fun hx => Set.disjoint_left.mp hcores hx hp2core
  have hp2notA : p2 ∉ closure (D1.lower (5 * Real.pi)) := by
    rw [(D1.ordered_band 0 (5 * Real.pi) hzero hA (by positivity)).2.1]
    rintro (hx | ⟨z, hz, heq⟩)
    · exact hp2notzero hx
    · apply hp2notcore
      refine ⟨z, ?_, heq⟩
      change -epsilon⁻¹ ≤ z.val.2 ∧ z.val.2 ≤ epsilon⁻¹
      constructor <;> linarith [hz.1, hz.2, Real.pi_pos]
  simpa only [D1.closure_lower_eq_compl_upper (5 * Real.pi) hA,
    mem_compl_iff, not_not] using hp2notA

section CompatibleMetric

variable [I.Boundaryless] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance outwardComparisonC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

private theorem exists_ray_of_neck [NoncompactSpace N]
    (W1 : SpatialNeckWitness h y1 p1 epsilon) (hEnorm : IsMetricNorm (I := I) h)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h) :
    ∃ c : ℝ≥0 → N, Isometry c := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W1.dimension_three]; norm_num⟩
  let _ : CompleteSpace N := completeMetric_compatible_completeSpace h hEnorm W1.complete
  by_contra! hno
  have hcompact := isCompact_rayBusemannSublevel h hEnorm hsec p1 (k := 0)
  have heq : rayBusemannSublevel p1 0 = univ := by
    apply eq_univ_of_forall
    intro q c hc _hc0
    exact False.elim (hno c hc)
  rw [heq] at hcompact
  exact noncompact_univ N hcompact

theorem outward_scalar_le [NoncompactSpace N]
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    (hcores : Disjoint W1.core W2.core)
    (horder : closure (D1.lower 0) ⊆ D2.lower 0) :
    metricScalarAt (I := I) h p2 ≤ 144 * metricScalarAt (I := I) h p1 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W1.dimension_three]; norm_num⟩
  let _ : CompleteSpace N := completeMetric_compatible_completeSpace h hEnorm W1.complete
  obtain ⟨c, hc⟩ := exists_ray_of_neck W1 hEnorm hsec
  have hp2out := D1.outer_center_mem_upper D2 hsmall hcores horder
  have hlevels := D1.busemann_outward_lt hEnorm hsmall hsec hc hp2out
  have hproper := D1.busemann_isProperMap hEnorm hsmall hsec hc
  have hbelow := D1.busemann_bddBelow hEnorm hsmall hsec hc
  have hmono := busemann_level_diameter_le h hEnorm hsec hc hproper hbelow
    (ciInf_le hbelow p1) hlevels.le
  have hlower := (D1.busemann_level_diam_bounds hEnorm hsmall hsec hc).1
  have hupper := (D2.busemann_level_diam_bounds hEnorm hsmall hsec hc).2
  have hscales : spatialNeckScale h p1 ≤ 12 * spatialNeckScale h p2 := by
    have hmul : (11 * Real.pi) * spatialNeckScale h p1 ≤
        (11 * Real.pi) * (12 * spatialNeckScale h p2) := by
      nlinarith
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < 11 * Real.pi)).mp hmul
  have hR1 := W1.scalar_pos
  have hR2 := W2.scalar_pos
  have hsqrt1 : 0 < Real.sqrt (metricScalarAt (I := I) h p1) := Real.sqrt_pos.mpr hR1
  have hsqrt2 : 0 < Real.sqrt (metricScalarAt (I := I) h p2) := Real.sqrt_pos.mpr hR2
  have hratio : Real.sqrt 2 / Real.sqrt (metricScalarAt (I := I) h p1) ≤
      (12 * Real.sqrt 2) / Real.sqrt (metricScalarAt (I := I) h p2) := by
    simpa only [spatialNeckScale, mul_div_assoc] using hscales
  have hcross := (div_le_div_iff₀ hsqrt1 hsqrt2).mp hratio
  have hsqrt : Real.sqrt (metricScalarAt (I := I) h p2) ≤
      12 * Real.sqrt (metricScalarAt (I := I) h p1) := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp
    nlinarith
  have hsq := (sq_le_sq₀ hsqrt2.le (by positivity :
    0 ≤ 12 * Real.sqrt (metricScalarAt (I := I) h p1))).mpr hsqrt
  rw [mul_pow, Real.sq_sqrt hR2.le, Real.sq_sqrt hR1.le] at hsq
  norm_num at hsq
  exact hsq

end CompatibleMetric

end SpatialNeckSideData

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckEscapingContradiction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [NoncompactSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance escapingNeckC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

theorem SpatialNeckSideData.exists_scalar_bounded_subsequence
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (D : ∀ i : ℕ, SpatialNeckSideData (W i))
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (W i).core (W j).core))
    (hescape : Tendsto centers atTop (cocompact N)) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∀ n : ℕ,
      metricScalarAt (I := I) h (centers (phi n)) ≤
        144 * metricScalarAt (I := I) h (centers (phi 0)) := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [(W 0).dimension_three]; norm_num⟩
  let _ : CompleteSpace N := completeMetric_compatible_completeSpace h hEnorm (W 0).complete
  have hray : ∃ c : ℝ≥0 → N, Isometry c := by
    by_contra! hno
    have hcompact := isCompact_rayBusemannSublevel h hEnorm hsec
      (centers 0) (k := 0)
    have heq : rayBusemannSublevel (centers 0) 0 = univ := by
      apply eq_univ_of_forall
      intro q c hc _hc0
      exact False.elim (hno c hc)
    rw [heq] at hcompact
    exact noncompact_univ N hcompact
  obtain ⟨c, hc⟩ := hray
  obtain ⟨q, _hvalue, hmin⟩ := (D 0).exists_busemann_minimum hEnorm hsmall hsec hc
  obtain ⟨phi, hphi, _havoid, hnested⟩ := exists_outward_spatialNeck_subsequence W D
    hEnorm hsmall hsec hc q hmin hcores hescape
  have horder (n : ℕ) :
      closure ((D (phi 0)).lower 0) ⊆ (D (phi (n + 1))).lower 0 := by
    induction n with
    | zero => exact hnested 0
    | succ n ih =>
      intro x hx
      exact hnested (n + 1) (subset_closure (ih hx))
  refine ⟨phi, hphi, ?_⟩
  intro n
  cases n with
  | zero =>
    have hpos := (W (phi 0)).scalar_pos
    linarith
  | succ n =>
    exact (D (phi 0)).outward_scalar_le (D (phi (n + 1))) hEnorm hsmall hsec
      (hcores (hphi (Nat.succ_pos n)).ne) (horder n)


theorem exists_scalarBounded_spatialNeck_subsequence
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (W i).core (W j).core))
    (hescape : Tendsto centers atTop (cocompact N)) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∀ n : ℕ,
      metricScalarAt (I := I) h (centers (phi n)) ≤
        144 * metricScalarAt (I := I) h (centers (phi 0)) := by
  classical
  choose W' _hchoice _hsphere hcore _himage hside using
    fun i : ℕ => (W i).exists_ordered_compact_end_sides hsec
  let D : ∀ i : ℕ, SpatialNeckSideData (W' i) := fun i => Classical.choice (hside i)
  have hcores' : Pairwise (fun i j : ℕ => Disjoint (W' i).core (W' j).core) := by
    intro i j hij
    simpa only [hcore i, hcore j] using hcores hij
  exact SpatialNeckSideData.exists_scalar_bounded_subsequence W' D hEnorm hsmall
    hsec.toNonnegative hcores' hescape

theorem not_tendsto_scalar_of_disjoint_escaping_necks
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (W i).core (W j).core))
    (hescape : Tendsto centers atTop (cocompact N)) :
    ¬ Tendsto (fun i => metricScalarAt (I := I) h (centers i)) atTop atTop := by
  obtain ⟨phi, hphi, hbound⟩ :=
    exists_scalarBounded_spatialNeck_subsequence W hEnorm hsmall hsec hcores hescape
  intro hdiverges
  apply (not_bddAbove_of_tendsto_atTop (hdiverges.comp hphi.tendsto_atTop))
  refine ⟨144 * metricScalarAt (I := I) h (centers (phi 0)), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hbound n

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckEscapingContradiction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckHighCurvature.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance highCurvatureNeckC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

theorem not_tendsto_scalar_spatialNeck_centers_of_nonnegative
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h) :
    ¬ Tendsto (fun i => metricScalarAt (I := I) h (centers i)) atTop atTop := by
  classical
  intro hscalar
  have hcont := (metricScalar_smooth (I := I) h).continuous
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [(W 0).dimension_three]; norm_num⟩
  let _ : ProperSpace N := completeMetric_compatible_properSpace h hEnorm (W 0).complete
  let _ : NoncompactSpace N := ⟨by
    intro hcompact
    have hbounded : BddAbove (range (fun q : N => metricScalarAt (I := I) h q)) := by
      simpa only [image_univ] using (hcompact.image hcont).bddAbove
    apply not_bddAbove_of_tendsto_atTop hscalar
    apply hbounded.mono
    rintro _ ⟨i, rfl⟩
    exact ⟨centers i, rfl⟩⟩
  let _ : CompleteSpace N := completeMetric_compatible_completeSpace h hEnorm (W 0).complete
  let _ : LocallyPathConnectedSpace N :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  have hends : ¬ HasAtLeastEnds N 2 := by
    intro htwo
    obtain ⟨C, hC⟩ := exists_metricScalarAt_le_of_nonnegative_ricci_of_two_ends h (W 0).complete
      (fun x v => ricciTensor_nonneg_of_sectionalNonnegative h x (hsec x) v) htwo
    apply not_bddAbove_of_tendsto_atTop hscalar
    exact ⟨C, by rintro _ ⟨i, rfl⟩; exact hC (centers i)⟩
  obtain ⟨S, _hSne, hScompact, _hconv, _hboundary, r, hrange, hr, _hfix⟩ :=
    exists_soul_homotopic_retraction h hEnorm hsec
  have hrad := tendsto_dist_atTop_of_continuous_values_atTop hcont hscalar (centers 0)
  obtain ⟨R, hSR⟩ := hScompact.isBounded.subset_closedBall (centers 0)
  have hevent : ∀ᶠ i in atTop,
      (W i).core ⊆ Metric.ball (centers i) 1 ∧ Disjoint S (W i).core := by
    filter_upwards [eventually_spatialNeck_core_subset_ball W hEnorm hsmall hscalar 1
      (by norm_num), hrad.eventually_gt_atTop (R + 1)] with i hcore hfar
    refine ⟨hcore, Set.disjoint_left.mpr ?_⟩
    intro q hqS hqcore
    have hqR : dist (centers 0) q ≤ R := by
      simpa only [Metric.mem_closedBall, dist_comm] using hSR hqS
    have hqi : dist q (centers i) < 1 := hcore hqcore
    have htriangle := dist_triangle (centers 0) q (centers i)
    linarith
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp hevent
  have hshift : Tendsto (fun n : ℕ => i0 + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat i0
  have htail : Tendsto (fun n => dist (centers 0) (centers (i0 + n))) atTop atTop :=
    hrad.comp hshift
  obtain ⟨phi, hphi, hballs⟩ :=
    exists_disjoint_closedBall_subsequence (centers 0) htail 1 (by norm_num)
  let psi : ℕ → ℕ := fun n => i0 + phi n
  have hpsi : StrictMono psi := fun i j hij => Nat.add_lt_add_left (hphi hij) i0
  have hcores (n : ℕ) : (W (psi n)).core ⊆ Metric.closedBall (centers (psi n)) 1 :=
    (hi0 (psi n) (Nat.le_add_right i0 (phi n))).1.trans Metric.ball_subset_closedBall
  have hdisjoint : Pairwise (fun i j : ℕ => Disjoint (W (psi i)).core (W (psi j)).core) := by
    intro i j hij
    exact (hballs hij).mono (hcores i) (hcores j)
  have hescape : Tendsto (fun n => centers (psi n)) atTop (cocompact N) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (centers 0)
    simpa only [Function.comp_def, dist_comm] using hrad.comp hpsi.tendsto_atTop
  have havoid (n : ℕ) : Disjoint (range r) (W (psi n)).centralSphere := by
    rw [hrange]
    exact ((hi0 (psi n) (Nat.le_add_right i0 (phi n))).2).mono_right
      (W (psi n)).centralSphere_subset_core
  choose W' _hchoice _hsphere hcore _himage hside using fun n : ℕ =>
    (W (psi n)).exists_ordered_compact_end_sides_of_homotopic_disjoint r hr (havoid n) hends
  let D : ∀ n : ℕ, SpatialNeckSideData (W' n) := fun n => Classical.choice (hside n)
  have hcores' : Pairwise (fun i j : ℕ => Disjoint (W' i).core (W' j).core) := by
    intro i j hij
    simpa only [hcore i, hcore j] using hdisjoint hij
  obtain ⟨theta, htheta, hbound⟩ :=
    SpatialNeckSideData.exists_scalar_bounded_subsequence W' D hEnorm hsmall hsec hcores' hescape
  apply not_bddAbove_of_tendsto_atTop
    (hscalar.comp (hpsi.comp htheta).tendsto_atTop)
  refine ⟨144 * metricScalarAt (I := I) h (centers (psi (theta 0))), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hbound n

theorem not_tendsto_scalar_spatialNeck_centers
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    ¬ Tendsto (fun i => metricScalarAt (I := I) h (centers i)) atTop atTop := by
  exact not_tendsto_scalar_spatialNeck_centers_of_nonnegative W hEnorm hsmall hsec.toNonnegative

theorem bddAbove_scalar_spatialNeck_centers_of_nonnegative
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h) :
    BddAbove (range (fun i => metricScalarAt (I := I) h (centers i))) := by
  classical
  by_contra hunbounded
  have hlarge (n : ℕ) : ∃ i : ℕ, (n : ℝ) < metricScalarAt (I := I) h (centers i) := by
    obtain ⟨a, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.mp hunbounded (n : ℝ)
    exact ⟨i, hi⟩
  choose idx hidx using hlarge
  have hdiverges : Tendsto (fun n => metricScalarAt (I := I) h (centers (idx n))) atTop atTop :=
    tendsto_atTop_mono (fun n => (hidx n).le) (tendsto_natCast_atTop_atTop (R := ℝ))
  exact not_tendsto_scalar_spatialNeck_centers_of_nonnegative
    (fun n => W (idx n)) hEnorm hsmall hsec hdiverges


theorem bddAbove_scalar_spatialNeck_centers
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    BddAbove (range (fun i => metricScalarAt (I := I) h (centers i))) := by
  exact bddAbove_scalar_spatialNeck_centers_of_nonnegative W hEnorm hsmall hsec.toNonnegative

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckHighCurvature.lean ======
