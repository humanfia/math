module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.MetricSpace.Cauchy
public import Poincare.Geometrization.Chapter04.LocalCompactness

@[expose] public section

/-!
# GC blueprint, Chapter 4: the controlled comparison radius

This file formalizes AC02.  Mathlib does not presently provide an intrinsic
path metric or Alexandrov lower-curvature typeclass, so the two pieces are
kept explicit:

* `IsIntrinsicMetricOn` records the precise facts about the intrinsic metric
  used by the written proof; and
* `LocalToponogovMinusOne` is the source-qualified KL Section 3.3 input, with
  its complete-ball and side-length safeguards visible in its type.

The theorem `exists_controlled_radial_comparison` proves the entire `8R`,
`6R`, `4R`, and `3R` domain verification before invoking that input.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A separate copy of an ambient region on which an intrinsic metric can be
installed without competing with the canonical restricted ambient metric on
`Subtype`. -/
structure IntrinsicRegion {X : Type*} (U : Set X) where
  val : X
  property : val ∈ U

namespace IntrinsicRegion

instance {X : Type*} {U : Set X} : CoeOut (IntrinsicRegion U) X := ⟨val⟩

@[simp] theorem coe_mk {X : Type*} {U : Set X} (x : X) (hx : x ∈ U) :
    ((⟨x, hx⟩ : IntrinsicRegion U) : X) = x := rfl

@[ext] theorem ext {X : Type*} {U : Set X} {u v : IntrinsicRegion U}
    (h : u.val = v.val) : u = v := by
  cases u
  cases v
  simp_all

/-- The equivalence with the usual subtype, used only to transport the metric
supplied by the intrinsic-geometry input. -/
def equivSubtype {X : Type*} (U : Set X) : IntrinsicRegion U ≃ U where
  toFun z := ⟨z.val, z.property⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl

end IntrinsicRegion

/-- Transport a supplied intrinsic metric from the region subtype to the
separate intrinsic-region carrier. -/
@[instance_reducible] def intrinsicRegionMetricSpace
    {X : Type*} {U : Set X} (dU : MetricSpace U) :
    MetricSpace (IntrinsicRegion U) :=
  MetricSpace.induced (IntrinsicRegion.equivSubtype U)
    (IntrinsicRegion.equivSubtype U).injective dU

/-- The cosine of the included angle of a hyperbolic comparison triangle,
expressed in terms of its three side lengths.  The value in the degenerate
case is immaterial for AC02; AC03 handles a radial endpoint equal to the
vertex separately. -/
def hyperbolicComparisonCosine (a b c : ℝ) : ℝ :=
  if a = 0 ∨ b = 0 then 1
  else (Real.cosh a * Real.cosh b - Real.cosh c) /
    (Real.sinh a * Real.sinh b)

/-- Hyperbolic comparison distance between points at fractions `s` and `t`
of the two radial sides of a triangle with side lengths `a`, `b`, and `c`.
For nondegenerate triangle data this is exactly the hyperbolic cosine law.
-/
def hyperbolicRadialModelDistance
    (a b c s t : ℝ) : ℝ :=
  if a = 0 then |t * b|
  else if b = 0 then |s * a|
  else Real.arcosh
    (Real.cosh (s * a) * Real.cosh (t * b) -
      Real.sinh (s * a) * Real.sinh (t * b) *
        hyperbolicComparisonCosine a b c)

/-- The lower comparison inequality in curvature `-1` for two minimizing
radial paths with common initial point. -/
def HasRadialLowerComparisonAtMinusOne
    {Z : Type*} [MetricSpace Z]
    (q x y : Z) (γx γy : Curve 0 1 Z) : Prop :=
  ∀ s t : Set.Icc (0 : ℝ) 1,
    hyperbolicRadialModelDistance
        (dist q x) (dist q y) (dist x y) (s : ℝ) (t : ℝ) ≤
      dist (γx s) (γy t)

/-- Exact interface between an ambient metric and an intrinsic path metric
on an open region.  The third field is the only global path-metric fact used
in AC02: an ambient minimizing path that stays in the region realizes the
same endpoint distance intrinsically. -/
structure IsIntrinsicMetricOn
    {X : Type*} [MetricSpace X] (U : Set X)
    [MetricSpace (IntrinsicRegion U)] : Prop where
  ambient_le : ∀ u v : IntrinsicRegion U, dist (u : X) (v : X) ≤ dist u v
  locally_eq : ∀ u : IntrinsicRegion U, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ v : IntrinsicRegion U, dist (u : X) (v : X) < ρ →
      dist u v = dist (u : X) (v : X)
  eq_of_ambient_minimizer : ∀ {u v : IntrinsicRegion U} {γ : Curve 0 1 X},
    IsConstantSpeedMinimizing γ (u : X) (v : X) →
    (∀ t, γ t ∈ U) → dist u v = dist (u : X) (v : X)

/-- A complete ambient space makes an intrinsic closed ball complete whenever
its ambient realization stays inside the region.  This is the Cauchy-sequence
argument used in AC02; completeness of the open subtype is never assumed. -/
theorem isComplete_intrinsic_closedBall_of_ambient_closedBall_subset
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : Set X} [MetricSpace (IntrinsicRegion U)]
    (hU : IsIntrinsicMetricOn U) {v : IntrinsicRegion U} {r : ℝ}
    (hsubset : Metric.closedBall (v : X) r ⊆ U) :
    IsComplete (Metric.closedBall v r) := by
  apply completeSpace_coe_iff_isComplete.mp
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have huAmbient : CauchySeq (fun n : ℕ ↦ ((u n : IntrinsicRegion U) : X)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    exact (hU.ambient_le (u m) (u n)).trans_lt (hN m hm n hn)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete huAmbient
  have hzAmbientBall : z ∈ Metric.closedBall (v : X) r := by
    apply Metric.isClosed_closedBall.mem_of_tendsto hz
    filter_upwards [] with n
    rw [Metric.mem_closedBall]
    exact (hU.ambient_le (u n) v).trans (Metric.mem_closedBall.mp (u n).2)
  let zU : IntrinsicRegion U := ⟨z, hsubset hzAmbientBall⟩
  have huIntrinsic : Tendsto (fun n : ℕ ↦ (u n : IntrinsicRegion U)) atTop (nhds zU) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ, hρ, hlocal⟩ := hU.locally_eq zU
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (min ε ρ)
      (lt_min hε hρ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hamb : dist ((u n : IntrinsicRegion U) : X) z < min ε ρ := hN n hn
    have hambρ : dist (zU : X) ((u n : IntrinsicRegion U) : X) < ρ := by
      rw [dist_comm]
      exact hamb.trans_le (min_le_right _ _)
    calc
      dist (u n : IntrinsicRegion U) zU =
          dist zU (u n : IntrinsicRegion U) := dist_comm _ _
      _ = dist (zU : X) ((u n : IntrinsicRegion U) : X) := hlocal (u n) hambρ
      _ = dist ((u n : IntrinsicRegion U) : X) z := dist_comm _ _
      _ < ε := hamb.trans_le (min_le_left _ _)
  have hzIntrinsicBall : zU ∈ Metric.closedBall v r := by
    apply Metric.isClosed_closedBall.mem_of_tendsto huIntrinsic
    exact Eventually.of_forall fun n ↦ (u n).2
  exact ⟨⟨zU, hzIntrinsicBall⟩, tendsto_subtype_rng.mpr huIntrinsic⟩

/-- In the `8R`-ball, intrinsic closed `6R`-balls centered in the ambient
`2R`-ball are complete.  The strict ambient margin is the reason for the
constants `8` and `6`. -/
theorem isComplete_intrinsic_closedBall_six_mul
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {p : X} {R : ℝ} (hR : 0 < R)
    (dU : MetricSpace (Metric.ball p (8 * R)))
    (hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball p (8 * R)))
    (v : IntrinsicRegion (Metric.ball p (8 * R)))
    (hv : (v : X) ∈ Metric.ball p (2 * R)) :
    letI := intrinsicRegionMetricSpace dU
    IsComplete (Metric.closedBall v (6 * R)) := by
  letI := intrinsicRegionMetricSpace dU
  apply isComplete_intrinsic_closedBall_of_ambient_closedBall_subset hU
  intro z hz
  rw [Metric.mem_ball]
  have hzv : dist z (v : X) ≤ 6 * R := Metric.mem_closedBall.mp hz
  have hvp : dist (v : X) p < 2 * R := Metric.mem_ball.mp hv
  calc
    dist z p ≤ dist z (v : X) + dist (v : X) p := dist_triangle _ _ _
    _ < 6 * R + 2 * R := add_lt_add_of_le_of_lt hzv hvp
    _ = 8 * R := by ring

/-- Any two points of the ambient `2R`-ball have equal ambient and intrinsic
distance in the `8R`-region.  AC01 supplies an ambient minimizer in the
closed `4R`-ball, which is strictly contained in the region. -/
theorem intrinsic_dist_eq_ambient_of_mem_ball_two_mul
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p : X} {R : ℝ} (hR : 0 < R)
    [LocallyCompactSpace (Metric.ball p (8 * R))]
    (dU : MetricSpace (Metric.ball p (8 * R)))
    (hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball p (8 * R)))
    (u v : IntrinsicRegion (Metric.ball p (8 * R)))
    (hu : (u : X) ∈ Metric.ball p (2 * R))
    (hv : (v : X) ∈ Metric.ball p (2 * R)) :
    letI := intrinsicRegionMetricSpace dU
    dist u v = dist (u : X) (v : X) := by
  letI := intrinsicRegionMetricSpace dU
  have huClosed : (u : X) ∈ Metric.closedBall p (2 * R) :=
    Metric.ball_subset_closedBall hu
  have hvClosed : (v : X) ∈ Metric.closedBall p (2 * R) :=
    Metric.ball_subset_closedBall hv
  obtain ⟨γ, hγ, hγmem⟩ :=
    exists_minimizingPath_of_locallyCompact_ball hX p
      (r := 2 * R) (L := 8 * R) (by positivity) (by nlinarith)
      huClosed hvClosed
  apply hU.eq_of_ambient_minimizer hγ
  intro t
  rw [Metric.mem_ball]
  have ht : γ t ∈ Metric.closedBall p (2 * (2 * R)) := hγmem t
  have := Metric.mem_closedBall.mp ht
  nlinarith

/-- Source-qualified local Toponogov input in curvature `-1`.  Its hypotheses
are exactly the safeguards checked in AC02: both radial paths are minimizing,
all three sides of every radial subtriangle are shorter than `D`, and the
closed `2D`-ball at every possible vertex is complete. -/
def LocalToponogovMinusOne
    {Z : Type*} [MetricSpace Z] : Prop :=
  ∀ (D : ℝ), 0 < D →
    ∀ {q x y : Z} {γx γy : Curve 0 1 Z},
      IsConstantSpeedMinimizing γx q x →
      IsConstantSpeedMinimizing γy q y →
      (∀ s, dist q (γx s) < D) →
      (∀ t, dist q (γy t) < D) →
      (∀ s t, dist (γx s) (γy t) < D) →
      (∀ z ∈ Set.range γx ∪ Set.range γy,
        IsComplete (Metric.closedBall z (2 * D))) →
      HasRadialLowerComparisonAtMinusOne q x y γx γy

/-- Core of AC02 for two already chosen ambient minimizing paths.  The factor
`8` supplies a sufficient controlled domain for every radial subtriangle.  All
numerical and metric-domain obligations are proved here.  The sole
source-qualified hypothesis is `LocalToponogovMinusOne`, the comparison
theorem itself.

Besides the comparison conclusion, the result exposes the two ambient radial
minimizers, their strict containment in `B(p,2R)`, equality of ambient and
intrinsic distances throughout that ball, and completeness of every intrinsic
closed `6R`-ball needed by the cited theorem. -/
theorem controlled_radial_comparison_of_minimizers
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p q x y : X} {R : ℝ}
    (hR : 0 < R)
    [LocallyCompactSpace (Metric.ball p (8 * R))]
    (hq : q ∈ Metric.ball p (R / 2))
    (hx : x ∈ Metric.closedBall p R)
    (hy : y ∈ Metric.closedBall p R)
    (γx γy : Curve 0 1 X)
    (hγx : IsConstantSpeedMinimizing γx q x)
    (hγy : IsConstantSpeedMinimizing γy q y)
    (dU : MetricSpace (Metric.ball p (8 * R)))
    (hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball p (8 * R)))
    (hTop : letI := intrinsicRegionMetricSpace dU;
      LocalToponogovMinusOne
        (Z := IntrinsicRegion (Metric.ball p (8 * R)))) :
    letI := intrinsicRegionMetricSpace dU
    (∀ s, γx s ∈ Metric.ball p (2 * R)) ∧
      (∀ t, γy t ∈ Metric.ball p (2 * R)) ∧
      (∀ u v : IntrinsicRegion (Metric.ball p (8 * R)),
        (u : X) ∈ Metric.ball p (2 * R) →
        (v : X) ∈ Metric.ball p (2 * R) →
        dist u v = dist (u : X) (v : X)) ∧
      (∀ v : IntrinsicRegion (Metric.ball p (8 * R)),
        (v : X) ∈ Metric.ball p (2 * R) →
        IsComplete (Metric.closedBall v (6 * R))) ∧
      HasRadialLowerComparisonAtMinusOne q x y γx γy := by
  letI := intrinsicRegionMetricSpace dU
  have hqx : dist q x < 3 * R / 2 := by
    have hqp : dist q p < R / 2 := Metric.mem_ball.mp hq
    have hpx : dist p x ≤ R := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hx
    exact (dist_triangle q p x).trans_lt (by linarith)
  have hqy : dist q y < 3 * R / 2 := by
    have hqp : dist q p < R / 2 := Metric.mem_ball.mp hq
    have hpy : dist p y ≤ R := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hy
    exact (dist_triangle q p y).trans_lt (by linarith)
  let zero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hγxZero : γx zero = q := hγx.2.1.1
  have hγyZero : γy zero = q := hγy.2.1.1
  have hγxRadial (s : Set.Icc (0 : ℝ) 1) : dist (γx s) q ≤ dist q x := by
    calc
      dist (γx s) q = dist (γx s) (γx zero) := by rw [hγxZero]
      _ = |(s : ℝ) - (zero : ℝ)| * dist q x := hγx.2.2 s zero
      _ = (s : ℝ) * dist q x := by
        simp only [zero, sub_zero, abs_of_nonneg s.2.1]
      _ ≤ 1 * dist q x :=
        mul_le_mul_of_nonneg_right s.2.2 dist_nonneg
      _ = dist q x := one_mul _
  have hγyRadial (t : Set.Icc (0 : ℝ) 1) : dist (γy t) q ≤ dist q y := by
    calc
      dist (γy t) q = dist (γy t) (γy zero) := by rw [hγyZero]
      _ = |(t : ℝ) - (zero : ℝ)| * dist q y := hγy.2.2 t zero
      _ = (t : ℝ) * dist q y := by
        simp only [zero, sub_zero, abs_of_nonneg t.2.1]
      _ ≤ 1 * dist q y :=
        mul_le_mul_of_nonneg_right t.2.2 dist_nonneg
      _ = dist q y := one_mul _
  have hγxTwo (s : Set.Icc (0 : ℝ) 1) :
      γx s ∈ Metric.ball p (2 * R) := by
    rw [Metric.mem_ball]
    have hqp : dist q p < R / 2 := Metric.mem_ball.mp hq
    calc
      dist (γx s) p ≤ dist (γx s) q + dist q p := dist_triangle _ _ _
      _ < 3 * R / 2 + R / 2 :=
        add_lt_add_of_le_of_lt ((hγxRadial s).trans hqx.le) hqp
      _ = 2 * R := by ring
  have hγyTwo (t : Set.Icc (0 : ℝ) 1) :
      γy t ∈ Metric.ball p (2 * R) := by
    rw [Metric.mem_ball]
    have hqp : dist q p < R / 2 := Metric.mem_ball.mp hq
    calc
      dist (γy t) p ≤ dist (γy t) q + dist q p := dist_triangle _ _ _
      _ < 3 * R / 2 + R / 2 :=
        add_lt_add_of_le_of_lt ((hγyRadial t).trans hqy.le) hqp
      _ = 2 * R := by ring
  have htwoEight : Metric.ball p (2 * R) ⊆ Metric.ball p (8 * R) :=
    Metric.ball_subset_ball (by nlinarith)
  let qU : IntrinsicRegion (Metric.ball p (8 * R)) := ⟨q, htwoEight (by
    rw [Metric.mem_ball]
    exact (Metric.mem_ball.mp hq).trans (by nlinarith))⟩
  let xU : IntrinsicRegion (Metric.ball p (8 * R)) := ⟨x, htwoEight (by
    exact Metric.closedBall_subset_ball (by nlinarith) hx)⟩
  let yU : IntrinsicRegion (Metric.ball p (8 * R)) := ⟨y, htwoEight (by
    exact Metric.closedBall_subset_ball (by nlinarith) hy)⟩
  let γxU : Curve 0 1 (IntrinsicRegion (Metric.ball p (8 * R))) :=
    fun s ↦ ⟨γx s, htwoEight (hγxTwo s)⟩
  let γyU : Curve 0 1 (IntrinsicRegion (Metric.ball p (8 * R))) :=
    fun t ↦ ⟨γy t, htwoEight (hγyTwo t)⟩
  have hqTwo : (qU : X) ∈ Metric.ball p (2 * R) := by
    change q ∈ Metric.ball p (2 * R)
    rw [Metric.mem_ball]
    exact (Metric.mem_ball.mp hq).trans (by nlinarith)
  have hxTwo : (xU : X) ∈ Metric.ball p (2 * R) := by
    change x ∈ Metric.ball p (2 * R)
    exact Metric.closedBall_subset_ball (by nlinarith) hx
  have hyTwo : (yU : X) ∈ Metric.ball p (2 * R) := by
    change y ∈ Metric.ball p (2 * R)
    exact Metric.closedBall_subset_ball (by nlinarith) hy
  have hdistEq (u v : IntrinsicRegion (Metric.ball p (8 * R)))
      (hu : (u : X) ∈ Metric.ball p (2 * R))
      (hv : (v : X) ∈ Metric.ball p (2 * R)) :
      dist u v = dist (u : X) (v : X) :=
    intrinsic_dist_eq_ambient_of_mem_ball_two_mul hX hR dU hU u v hu hv
  have hγxUMin : IsConstantSpeedMinimizing γxU qU xU := by
    have hcont : Continuous γxU := by
      rw [continuous_iff_continuous_dist]
      have hc : Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
          dist (γx z.1) (γx z.2)) := hγx.1.fst'.dist hγx.1.snd'
      convert hc using 1
      funext z
      exact hdistEq (γxU z.1) (γxU z.2) (hγxTwo z.1) (hγxTwo z.2)
    refine ⟨hcont, ?_, ?_⟩
    · constructor <;> apply IntrinsicRegion.ext
      · exact hγx.2.1.1
      · exact hγx.2.1.2
    · intro s t
      rw [hdistEq (γxU s) (γxU t) (hγxTwo s) (hγxTwo t),
        hdistEq qU xU hqTwo hxTwo]
      exact hγx.2.2 s t
  have hγyUMin : IsConstantSpeedMinimizing γyU qU yU := by
    have hcont : Continuous γyU := by
      rw [continuous_iff_continuous_dist]
      have hc : Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
          dist (γy z.1) (γy z.2)) := hγy.1.fst'.dist hγy.1.snd'
      convert hc using 1
      funext z
      exact hdistEq (γyU z.1) (γyU z.2) (hγyTwo z.1) (hγyTwo z.2)
    refine ⟨hcont, ?_, ?_⟩
    · constructor <;> apply IntrinsicRegion.ext
      · exact hγy.2.1.1
      · exact hγy.2.1.2
    · intro s t
      rw [hdistEq (γyU s) (γyU t) (hγyTwo s) (hγyTwo t),
        hdistEq qU yU hqTwo hyTwo]
      exact hγy.2.2 s t
  have hqxU : dist qU xU < 3 * R / 2 := by
    rw [hdistEq qU xU hqTwo hxTwo]
    exact hqx
  have hqyU : dist qU yU < 3 * R / 2 := by
    rw [hdistEq qU yU hqTwo hyTwo]
    exact hqy
  have hγxUZero : γxU zero = qU := by
    apply IntrinsicRegion.ext
    exact hγxZero
  have hγyUZero : γyU zero = qU := by
    apply IntrinsicRegion.ext
    exact hγyZero
  have hlegXSmall (s : Set.Icc (0 : ℝ) 1) :
      dist qU (γxU s) < 3 * R / 2 := by
    have hle : dist qU (γxU s) ≤ dist qU xU := by
      have hsabs : |(zero : ℝ) - (s : ℝ)| ≤ 1 := by
        simp only [zero, zero_sub, abs_neg, abs_of_nonneg s.2.1]
        exact s.2.2
      calc
        dist qU (γxU s) = dist (γxU zero) (γxU s) := by rw [hγxUZero]
        _ = |(zero : ℝ) - (s : ℝ)| * dist qU xU := hγxUMin.2.2 zero s
        _ ≤ 1 * dist qU xU :=
          mul_le_mul_of_nonneg_right hsabs dist_nonneg
        _ = dist qU xU := one_mul _
    exact hle.trans_lt hqxU
  have hlegYSmall (t : Set.Icc (0 : ℝ) 1) :
      dist qU (γyU t) < 3 * R / 2 := by
    have hle : dist qU (γyU t) ≤ dist qU yU := by
      have htabs : |(zero : ℝ) - (t : ℝ)| ≤ 1 := by
        simp only [zero, zero_sub, abs_neg, abs_of_nonneg t.2.1]
        exact t.2.2
      calc
        dist qU (γyU t) = dist (γyU zero) (γyU t) := by rw [hγyUZero]
        _ = |(zero : ℝ) - (t : ℝ)| * dist qU yU := hγyUMin.2.2 zero t
        _ ≤ 1 * dist qU yU :=
          mul_le_mul_of_nonneg_right htabs dist_nonneg
        _ = dist qU yU := one_mul _
    exact hle.trans_lt hqyU
  have hlegX (s : Set.Icc (0 : ℝ) 1) : dist qU (γxU s) < 3 * R :=
    (hlegXSmall s).trans (by nlinarith)
  have hlegY (t : Set.Icc (0 : ℝ) 1) : dist qU (γyU t) < 3 * R :=
    (hlegYSmall t).trans (by nlinarith)
  have hcross (s t : Set.Icc (0 : ℝ) 1) :
      dist (γxU s) (γyU t) < 3 * R := by
    calc
      dist (γxU s) (γyU t) ≤
          dist (γxU s) qU + dist qU (γyU t) := dist_triangle _ _ _
      _ < 3 * R / 2 + 3 * R / 2 := by
        apply add_lt_add
        · rw [dist_comm]
          exact hlegXSmall s
        · exact hlegYSmall t
      _ = 3 * R := by ring
  have hcomplete (z : IntrinsicRegion (Metric.ball p (8 * R)))
      (hz : z ∈ Set.range γxU ∪ Set.range γyU) :
      IsComplete (Metric.closedBall z (2 * (3 * R))) := by
    have hzTwo : (z : X) ∈ Metric.ball p (2 * R) := by
      rcases hz with hz | hz
      · obtain ⟨s, rfl⟩ := hz
        exact hγxTwo s
      · obtain ⟨t, rfl⟩ := hz
        exact hγyTwo t
    convert isComplete_intrinsic_closedBall_six_mul hR dU hU z hzTwo using 1 <;>
      ring_nf
  have hcomparisonU :
      HasRadialLowerComparisonAtMinusOne qU xU yU γxU γyU :=
    hTop (3 * R) (by positivity) hγxUMin hγyUMin hlegX hlegY hcross hcomplete
  have hcomparisonX :
      HasRadialLowerComparisonAtMinusOne q x y γx γy := by
    intro s t
    have h := hcomparisonU s t
    change hyperbolicRadialModelDistance
        (dist qU xU) (dist qU yU) (dist xU yU) (s : ℝ) (t : ℝ) ≤
      dist (γxU s) (γyU t) at h
    rw [hdistEq qU xU hqTwo hxTwo,
      hdistEq qU yU hqTwo hyTwo,
      hdistEq xU yU hxTwo hyTwo,
      hdistEq (γxU s) (γyU t) (hγxTwo s) (hγyTwo t)] at h
    exact h
  refine ⟨hγxTwo, hγyTwo, ?_, ?_, hcomparisonX⟩
  · exact hdistEq
  · intro v hv
    exact isComplete_intrinsic_closedBall_six_mul hR dU hU v hv

/-- AC02 in existential form: AC01 first chooses the two ambient minimizers,
then the controlled-radius theorem verifies all intrinsic domains and applies
the source-qualified local Toponogov input. -/
theorem exists_controlled_radial_comparison
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p q x y : X} {R : ℝ}
    (hR : 0 < R)
    [LocallyCompactSpace (Metric.ball p (8 * R))]
    (hq : q ∈ Metric.ball p (R / 2))
    (hx : x ∈ Metric.closedBall p R)
    (hy : y ∈ Metric.closedBall p R)
    (dU : MetricSpace (Metric.ball p (8 * R)))
    (hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball p (8 * R)))
    (hTop : letI := intrinsicRegionMetricSpace dU;
      LocalToponogovMinusOne
        (Z := IntrinsicRegion (Metric.ball p (8 * R)))) :
    letI := intrinsicRegionMetricSpace dU
    ∃ γx γy : Curve 0 1 X,
      IsConstantSpeedMinimizing γx q x ∧
      IsConstantSpeedMinimizing γy q y ∧
      (∀ s, γx s ∈ Metric.ball p (2 * R)) ∧
      (∀ t, γy t ∈ Metric.ball p (2 * R)) ∧
      (∀ u v : IntrinsicRegion (Metric.ball p (8 * R)),
        (u : X) ∈ Metric.ball p (2 * R) →
        (v : X) ∈ Metric.ball p (2 * R) →
        dist u v = dist (u : X) (v : X)) ∧
      (∀ v : IntrinsicRegion (Metric.ball p (8 * R)),
        (v : X) ∈ Metric.ball p (2 * R) →
        IsComplete (Metric.closedBall v (6 * R))) ∧
      HasRadialLowerComparisonAtMinusOne q x y γx γy := by
  letI := intrinsicRegionMetricSpace dU
  have hqR : q ∈ Metric.closedBall p R := by
    rw [Metric.mem_closedBall]
    have hqp : dist q p < R / 2 := Metric.mem_ball.mp hq
    linarith
  obtain ⟨γx, hγx, _hγxClosed⟩ :=
    exists_minimizingPath_of_locallyCompact_ball hX p
      (r := R) (L := 8 * R) hR (by nlinarith) hqR hx
  obtain ⟨γy, hγy, _hγyClosed⟩ :=
    exists_minimizingPath_of_locallyCompact_ball hX p
      (r := R) (L := 8 * R) hR (by nlinarith) hqR hy
  obtain ⟨hγxTwo, hγyTwo, hdistEq, hcomplete, hcomparison⟩ :=
    controlled_radial_comparison_of_minimizers hX hR hq hx hy
      γx γy hγx hγy dU hU hTop
  exact ⟨γx, γy, hγx, hγy, hγxTwo, hγyTwo,
    hdistEq, hcomplete, hcomparison⟩

end

end Poincare.Geometrization.Chapter04
