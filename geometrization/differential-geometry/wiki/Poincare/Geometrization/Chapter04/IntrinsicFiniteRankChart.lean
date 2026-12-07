module

public import Poincare.Geometrization.Chapter04.FiniteRankChart
public import Poincare.Geometrization.Chapter04.IntrinsicDimensionTransfer
public import Poincare.Geometrization.Chapter04.IntrinsicLocalCompleteness

@[expose] public section

/-!
# GC blueprint, Chapter 4: the intrinsic chart used in AC29

This file carries out the intrinsic part of AC29.  The intrinsic metric on
the ambient `8R`-ball is supplied through the AC13 interface.  Completeness
of the ambient space gives intrinsic local completeness.  A common open
four-point neighborhood is chosen inside the intrinsic `R/2`-ball, where
AC13 identifies every pairwise distance with its ambient counterpart.
An isometric coercion then transfers the ambient Hausdorff-dimension bound,
and AC28 supplies the intrinsic distance-coordinate chart.

The chart's transfer to an ambient ball is a separate step.  No local
compactness, regular tangent, or angular obstruction is assumed here.
-/

open Set Topology
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03 MeasureTheory

/-- Every positive-radius ball of a non-singleton length space contains
two distinct points, including on its separate intrinsic carrier. -/
theorem nontrivial_intrinsicRegion_of_ball
    {X : Type*} [MetricSpace X] [Nontrivial X]
    (hX : IsMetricLengthSpace X) {p : X} {L : ℝ} (hL : 0 < L)
    {U : Set X} (hU : U = Metric.ball p L) :
    Nontrivial (IntrinsicRegion U) := by
  have hp : p ∈ U := by
    rw [hU]
    exact Metric.mem_ball_self hL
  obtain ⟨w, hwp⟩ := exists_ne p
  have hpw : 0 < dist p w := dist_pos.mpr hwp.symm
  let t : ℝ := min (L / 2) (dist p w / 2)
  have ht : 0 < t := by
    dsimp only [t]
    exact lt_min (half_pos hL) (half_pos hpw)
  have htDist : t ≤ dist p w := by
    have htHalf : t ≤ dist p w / 2 := min_le_right _ _
    linarith
  obtain ⟨y, hpy, _⟩ :=
    hX.exists_radial_predecessor p w ht.le htDist (by norm_num : (0 : ℝ) < 1)
  have hy : y ∈ U := by
    rw [hU, Metric.mem_ball, dist_comm, hpy]
    have htHalf : t ≤ L / 2 := min_le_left _ _
    linarith
  have hpyNe : p ≠ y := dist_pos.mp (by simpa only [hpy] using ht)
  refine ⟨⟨⟨p, hp⟩, ⟨y, hy⟩, ?_⟩⟩
  intro heq
  exact hpyNe (congrArg IntrinsicRegion.val heq)

/-- AC13 supplies a complete intrinsic closed ball about every point of
an ambient open ball in a complete length space. -/
theorem intrinsicRegion_isLocallyComplete_of_ball
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p : X} {L : ℝ} (hL : 0 < L)
    {U : Set X} (hU : U = Metric.ball p L)
    [MetricSpace (IntrinsicRegion U)] (H : IntrinsicLengthMetricInput U) :
    IsLocallyCompleteMetricSpace (IntrinsicRegion U) := by
  intro q
  have hqball : dist p (q : X) < L := by
    have hqU : (q : X) ∈ U := q.property
    have hqballmem : (q : X) ∈ Metric.ball p L := by
      simpa only [hU] using hqU
    simpa only [Metric.mem_ball, dist_comm] using hqballmem
  let r : ℝ := (L - dist p (q : X)) / 8
  have hr : 0 < r := by dsimp only [r]; linarith
  have hbuffer : dist p (q : X) + 4 * r < L := by
    dsimp only [r]
    linarith
  refine ⟨r, hr, ?_⟩
  exact (intrinsic_local_completeness_without_compactness
    hX hL hU H q.property hr hbuffer).2.2.2.1

/-- The intrinsic output of the first part of AC29, with the common
comparison region and its pairwise ambient metric equality retained for
the subsequent ambient transport. -/
structure IntrinsicFiniteRankChart
    {X : Type*} [MetricSpace X] (U : Set X)
    [MetricSpace (IntrinsicRegion U)] (p : X) (R : ℝ) (n : ℕ) where
  basepoint : IntrinsicRegion U
  basepoint_coe : (basepoint : X) = p
  nontrivial_space : Nontrivial (IntrinsicRegion U)
  locally_complete : IsLocallyCompleteMetricSpace (IntrinsicRegion U)
  length_space : IsMetricLengthSpace (IntrinsicRegion U)
  region : Set (IntrinsicRegion U)
  region_open : IsOpen region
  basepoint_mem_region : basepoint ∈ region
  region_subset_ball : region ⊆ Metric.ball basepoint (R / 2)
  four_point : HasFourPointLowerComparisonAtMinusOneOn region
  dimension_bound : dimH region ≤ (n : ℝ≥0∞)
  dist_eq_ambient : ∀ u v : IntrinsicRegion U, u ∈ region → v ∈ region →
    dist u v = dist (u : X) (v : X)
  chart : FiniteRankChart (IntrinsicRegion U) region region n (finiteRankDistortion n)

/-- **AC29, the intrinsic chart before ambient transport.**

The dimension hypothesis is the printed ambient bound on `U`; no intrinsic
dimension hypothesis is added.  The intrinsic metric and local four-point
comparison are the explicit interfaces for the source's lower-comparison
convention. -/
theorem exists_intrinsicFiniteRankChart
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]
    (hX : IsMetricLengthSpace X) {p : X} {R : ℝ} (hR : 0 < R)
    {U : Set X} (hU : U = Metric.ball p (8 * R))
    [MetricSpace (IntrinsicRegion U)] (H : IntrinsicLengthMetricInput U)
    (hcurv : HasLocalFourPointLowerComparisonAtMinusOne (IntrinsicRegion U))
    {n : ℕ} (hn : 1 ≤ n) (hdimAmbient : dimH U ≤ (n : ℝ≥0∞)) :
    Nonempty (IntrinsicFiniteRankChart U p R n) := by
  have h8R : 0 < 8 * R := by positivity
  have hpU : p ∈ U := by
    rw [hU]
    exact Metric.mem_ball_self h8R
  let pU : IntrinsicRegion U := ⟨p, hpU⟩
  have hnontrivial : Nontrivial (IntrinsicRegion U) :=
    nontrivial_intrinsicRegion_of_ball hX h8R hU
  have hcomplete : IsLocallyCompleteMetricSpace (IntrinsicRegion U) :=
    intrinsicRegion_isLocallyComplete_of_ball hX h8R hU H
  obtain ⟨W, hWnhds, hWfour⟩ := hcurv pU
  obtain ⟨s, hs, hballW⟩ := Metric.mem_nhds_iff.mp hWnhds
  let t : ℝ := min s (R / 2)
  have ht : 0 < t := lt_min hs (half_pos hR)
  let Ω : Set (IntrinsicRegion U) := Metric.ball pU t
  have hΩopen : IsOpen Ω := Metric.isOpen_ball
  have hpΩ : pU ∈ Ω := Metric.mem_ball_self ht
  have hΩball : Ω ⊆ Metric.ball pU (R / 2) :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hΩW : Ω ⊆ W :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hballW
  have hΩfour : HasFourPointLowerComparisonAtMinusOneOn Ω := by
    intro q hq x hx y hy z hz
    exact hWfour q (hΩW hq) x (hΩW hx) y (hΩW hy) z (hΩW hz)
  have hΩambient : ∀ u : IntrinsicRegion U, u ∈ Ω →
      (u : X) ∈ Metric.closedBall p (R / 2) := by
    intro u hu
    have hdist := Metric.mem_ball.mp (hΩball hu)
    exact (H.intrinsic.ambient_le u pU).trans hdist.le
  have hΩdist : ∀ u v : IntrinsicRegion U, u ∈ Ω → v ∈ Ω →
      dist u v = dist (u : X) (v : X) := by
    intro u v hu hv
    exact intrinsic_dist_eq_ambient_on_inner_closedBall hX hU H hpU
      (half_pos hR) (by simp only [dist_self]; linarith)
      u v (hΩambient u hu) (hΩambient v hv)
  have hΩdim : dimH Ω ≤ (n : ℝ≥0∞) :=
    (dimH_intrinsic_subset_le_ambient_region Ω
      (fun u hu v hv ↦ hΩdist u v hu hv)).trans hdimAmbient
  obtain ⟨C⟩ := chart_in_every_comparison_neighborhood
    H.lengthSpace hcomplete hΩopen ⟨pU, hpΩ⟩ (Subset.refl Ω) hΩfour hn hΩdim
  exact ⟨{
    basepoint := pU
    basepoint_coe := rfl
    nontrivial_space := hnontrivial
    locally_complete := hcomplete
    length_space := H.lengthSpace
    region := Ω
    region_open := hΩopen
    basepoint_mem_region := hpΩ
    region_subset_ball := hΩball
    four_point := hΩfour
    dimension_bound := hΩdim
    dist_eq_ambient := hΩdist
    chart := C }⟩

end

end Poincare.Geometrization.Chapter04
