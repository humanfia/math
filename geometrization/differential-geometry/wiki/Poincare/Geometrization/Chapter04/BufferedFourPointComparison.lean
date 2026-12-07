module

public import Poincare.Geometrization.Chapter04.IntrinsicLocalCompleteness
public import Poincare.Geometrization.Chapter04.NonpositiveCurvatureComparison

@[expose] public section

/-!
# GC blueprint, Chapter 4: four-point comparison on an interior ball

AC36 uses local Toponogov only after checking its metric-domain safeguards.
Ambient minimizing paths with endpoints in the `R`-ball stay in the open
`2R`-ball.  Distances there agree with the intrinsic metric of the `16R`
region, and intrinsic closed `10R`-balls centered there are complete.
The ambient space need not be proper and the intrinsic region need not
be complete.
-/

open Set Topology
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The nearer-endpoint estimate, with strict endpoint radii, puts every
point of an ambient minimizer in the open doubled ball. -/
theorem minimizingPath_mem_ball_two_mul
    {X : Type*} [PseudoMetricSpace X] {o x y : X} {R : ℝ}
    {γ : Curve 0 1 X} (hγ : IsConstantSpeedMinimizing γ x y)
    (hx : x ∈ Metric.ball o R) (hy : y ∈ Metric.ball o R)
    (t : Set.Icc (0 : ℝ) 1) : γ t ∈ Metric.ball o (2 * R) := by
  let zero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let one : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hzero : γ zero = x := hγ.2.1.1
  have hone : γ one = y := hγ.2.1.2
  have hleftDist : dist (γ t) x = (t : ℝ) * dist x y := by
    calc
      dist (γ t) x = dist (γ t) (γ zero) := by rw [hzero]
      _ = |(t : ℝ) - (zero : ℝ)| * dist x y := hγ.2.2 t zero
      _ = (t : ℝ) * dist x y := by
        simp only [zero, sub_zero, abs_of_nonneg t.2.1]
  have hrightDist : dist (γ t) y = (1 - (t : ℝ)) * dist x y := by
    calc
      dist (γ t) y = dist (γ t) (γ one) := by rw [hone]
      _ = |(t : ℝ) - (one : ℝ)| * dist x y := hγ.2.2 t one
      _ = (1 - (t : ℝ)) * dist x y := by
        simp only [one]
        rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)]
        ring
  have hxR : dist x o < R := Metric.mem_ball.mp hx
  have hyR : dist y o < R := Metric.mem_ball.mp hy
  have hxy : dist x y ≤ dist x o + dist y o := by
    simpa only [dist_comm o y] using dist_triangle x o y
  have hleft := dist_triangle (γ t) x o
  have hright := dist_triangle (γ t) y o
  rw [hleftDist] at hleft
  rw [hrightDist] at hright
  rw [Metric.mem_ball]
  nlinarith

/-- AC01 supplies the ambient radial minimizers used in AC36.  Their
lengths are strictly below `2R` and all their points lie in the open
`2R`-ball, not merely the closed doubled ball. -/
theorem exists_minimizingPath_in_sixteen_buffer
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {o x y : X} {R : ℝ} (hR : 0 < R)
    [LocallyCompactSpace (Metric.ball o (16 * R))]
    (hx : x ∈ Metric.ball o R) (hy : y ∈ Metric.ball o R) :
    ∃ γ : Curve 0 1 X, IsConstantSpeedMinimizing γ x y ∧
      (∀ t, γ t ∈ Metric.ball o (2 * R)) ∧ dist x y < 2 * R := by
  obtain ⟨γ, hγ, _hγclosed⟩ := exists_minimizingPath_of_locallyCompact_ball
    hX o (r := R) (L := 16 * R) hR (by linarith)
      (Metric.ball_subset_closedBall hx) (Metric.ball_subset_closedBall hy)
  refine ⟨γ, hγ, minimizingPath_mem_ball_two_mul hγ hx hy, ?_⟩
  have hxR : dist x o < R := Metric.mem_ball.mp hx
  have hyR : dist o y < R := by simpa only [dist_comm] using Metric.mem_ball.mp hy
  exact (dist_triangle x o y).trans_lt (by linarith)

/-- AC13 already proves ambient-intrinsic metric agreement throughout
the controlled `2R`-ball: its four-radius buffer is only `8R < 16R`. -/
theorem intrinsic_dist_eq_ambient_on_ball_two_mul_sixteen
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {o : X} {R : ℝ} (hR : 0 < R)
    [MetricSpace (IntrinsicRegion (Metric.ball o (16 * R)))]
    (H : IntrinsicLengthMetricInput (Metric.ball o (16 * R)))
    (u v : IntrinsicRegion (Metric.ball o (16 * R)))
    (hu : (u : X) ∈ Metric.ball o (2 * R))
    (hv : (v : X) ∈ Metric.ball o (2 * R)) :
    dist u v = dist (u : X) (v : X) := by
  exact intrinsic_dist_eq_ambient_on_inner_closedBall hX rfl H
    (x := o) (h := 2 * R) (Metric.mem_ball_self (by positivity))
    (by positivity) (by simp only [dist_self]; linarith) u v
    (Metric.ball_subset_closedBall hu) (Metric.ball_subset_closedBall hv)

/-- Every side with endpoints in the controlled region is shorter than
`4R`, hence shorter than the `D = 5R` used in local Toponogov. -/
theorem intrinsic_dist_lt_four_mul_sixteen
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {o : X} {R : ℝ} (hR : 0 < R)
    [MetricSpace (IntrinsicRegion (Metric.ball o (16 * R)))]
    (H : IntrinsicLengthMetricInput (Metric.ball o (16 * R)))
    (u v : IntrinsicRegion (Metric.ball o (16 * R)))
    (hu : (u : X) ∈ Metric.ball o (2 * R))
    (hv : (v : X) ∈ Metric.ball o (2 * R)) : dist u v < 4 * R := by
  rw [intrinsic_dist_eq_ambient_on_ball_two_mul_sixteen hX hR H u v hu hv]
  calc
    dist (u : X) (v : X) ≤ dist (u : X) o + dist o (v : X) := dist_triangle _ _ _
    _ < 2 * R + 2 * R := add_lt_add (Metric.mem_ball.mp hu)
      (by simpa only [dist_comm] using Metric.mem_ball.mp hv)
    _ = 4 * R := by ring

/-- The explicit `10 + 2 = 12` ambient margin in AC36. -/
theorem ambient_closedBall_ten_mul_subset_ball_twelve_mul
    {X : Type*} [PseudoMetricSpace X] {o v : X} {R : ℝ}
    (hv : v ∈ Metric.ball o (2 * R)) :
    Metric.closedBall v (10 * R) ⊆ Metric.ball o (12 * R) := by
  intro z hz
  rw [Metric.mem_ball]
  calc
    dist z o ≤ dist z v + dist v o := dist_triangle _ _ _
    _ < 10 * R + 2 * R := add_lt_add_of_le_of_lt
      (Metric.mem_closedBall.mp hz) (Metric.mem_ball.mp hv)
    _ = 12 * R := by ring

/-- Ambient completeness supplies exactly the intrinsic closed `10R`
balls required by `D = 5R`, without completeness of the open region. -/
theorem isComplete_intrinsic_closedBall_ten_mul
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {o : X} {R : ℝ} (hR : 0 < R)
    [MetricSpace (IntrinsicRegion (Metric.ball o (16 * R)))]
    (H : IntrinsicLengthMetricInput (Metric.ball o (16 * R)))
    (v : IntrinsicRegion (Metric.ball o (16 * R)))
    (hv : (v : X) ∈ Metric.ball o (2 * R)) :
    IsComplete (Metric.closedBall v (10 * R)) := by
  apply isComplete_intrinsic_closedBall_of_ambient_closedBall_subset H.intrinsic
  exact (ambient_closedBall_ten_mul_subset_ball_twelve_mul hv).trans
    (Metric.ball_subset_ball (by linarith))

/-- The geometric core of AC36.  Only the three radial endpoints must
differ from the common vertex; neither the endpoints nor the selected
small radial points are required to be pairwise distinct. -/
theorem four_point_comparison_of_radial_distinct
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {o : X} {R κ : ℝ}
    (hR : 0 < R) (hκ : 0 ≤ κ)
    [LocallyCompactSpace (Metric.ball o (16 * R))]
    [MetricSpace (IntrinsicRegion (Metric.ball o (16 * R)))]
    (H : IntrinsicLengthMetricInput (Metric.ball o (16 * R)))
    (hdim : dimH (Set.univ : Set (IntrinsicRegion (Metric.ball o (16 * R)))) < ⊤)
    (hlocal : HasLocalFourPointLowerComparisonAtCurvature
      (IntrinsicRegion (Metric.ball o (16 * R))) (-κ))
    (hTop : LocalToponogovNonpositiveCurvature
      (Z := IntrinsicRegion (Metric.ball o (16 * R))) κ)
    {x : X} (hx : x ∈ Metric.ball o R) (y : Fin 3 → X)
    (hy : ∀ i, y i ∈ Metric.ball o R) (hxy : ∀ i, x ≠ y i) :
    nonpositiveCurvatureComparisonAngle (-κ) x (y 0) (y 1) +
        nonpositiveCurvatureComparisonAngle (-κ) x (y 1) (y 2) +
        nonpositiveCurvatureComparisonAngle (-κ) x (y 2) (y 0) ≤ 2 * Real.pi := by
  choose γ hγmin hγtwo _hγlength using
    fun i ↦ exists_minimizingPath_in_sixteen_buffer hX hR hx (hy i)
  have honeTwo : Metric.ball o R ⊆ Metric.ball o (2 * R) :=
    Metric.ball_subset_ball (by linarith)
  have htwoSixteen : Metric.ball o (2 * R) ⊆ Metric.ball o (16 * R) :=
    Metric.ball_subset_ball (by linarith)
  let xU : IntrinsicRegion (Metric.ball o (16 * R)) :=
    ⟨x, htwoSixteen (honeTwo hx)⟩
  let yU : Fin 3 → IntrinsicRegion (Metric.ball o (16 * R)) :=
    fun i ↦ ⟨y i, htwoSixteen (honeTwo (hy i))⟩
  let γU : Fin 3 → Curve 0 1 (IntrinsicRegion (Metric.ball o (16 * R))) :=
    fun i t ↦ ⟨γ i t, htwoSixteen (hγtwo i t)⟩
  have hxTwo : (xU : X) ∈ Metric.ball o (2 * R) := honeTwo hx
  have hyTwo (i : Fin 3) : (yU i : X) ∈ Metric.ball o (2 * R) := honeTwo (hy i)
  have hdistEq (u v : IntrinsicRegion (Metric.ball o (16 * R)))
      (hu : (u : X) ∈ Metric.ball o (2 * R))
      (hv : (v : X) ∈ Metric.ball o (2 * R)) :
      dist u v = dist (u : X) (v : X) :=
    intrinsic_dist_eq_ambient_on_ball_two_mul_sixteen hX hR H u v hu hv
  have hγUMin (i : Fin 3) : IsConstantSpeedMinimizing (γU i) xU (yU i) := by
    have hcont : Continuous (γU i) := by
      rw [continuous_iff_continuous_dist]
      have hc : Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
          dist (γ i z.1) (γ i z.2)) := (hγmin i).1.fst'.dist (hγmin i).1.snd'
      convert hc using 1
      funext z
      exact hdistEq (γU i z.1) (γU i z.2) (hγtwo i z.1) (hγtwo i z.2)
    refine ⟨hcont, ?_, ?_⟩
    · constructor <;> apply IntrinsicRegion.ext
      · exact (hγmin i).2.1.1
      · exact (hγmin i).2.1.2
    · intro s t
      rw [hdistEq (γU i s) (γU i t) (hγtwo i s) (hγtwo i t),
        hdistEq xU (yU i) hxTwo (hyTwo i)]
      exact (hγmin i).2.2 s t
  have hxyU (i : Fin 3) : xU ≠ yU i := by
    intro heq
    exact hxy i (congrArg (fun z : IntrinsicRegion (Metric.ball o (16 * R)) ↦ (z : X)) heq)
  have hlocallyCompact : LocallyCompactSpace (IntrinsicRegion (Metric.ball o (16 * R))) :=
    (intrinsicRegionHomeomorphSubtype H.intrinsic).isOpenEmbedding.locallyCompactSpace
  have hmonotone (i j : Fin 3) : HasRadialAngleMonotonicityAtCurvature
      (-κ) xU (yU i) (yU j) (γU i) (γU j) := by
    refine hTop hκ H.lengthSpace hlocallyCompact hdim hlocal
      (5 * R) (by positivity) (hγUMin i) (hγUMin j) ?_ ?_ ?_ ?_
    · intro s
      exact (intrinsic_dist_lt_four_mul_sixteen hX hR H xU (γU i s)
        hxTwo (hγtwo i s)).trans (by linarith)
    · intro t
      exact (intrinsic_dist_lt_four_mul_sixteen hX hR H xU (γU j t)
        hxTwo (hγtwo j t)).trans (by linarith)
    · intro s t
      exact (intrinsic_dist_lt_four_mul_sixteen hX hR H (γU i s) (γU j t)
        (hγtwo i s) (hγtwo j t)).trans (by linarith)
    · intro z hz
      have hzTwo : (z : X) ∈ Metric.ball o (2 * R) := by
        rcases hz with hz | hz
        · obtain ⟨s, rfl⟩ := hz
          exact hγtwo i s
        · obtain ⟨t, rfl⟩ := hz
          exact hγtwo j t
      rw [show (2 : ℝ) * (5 * R) = 10 * R by ring]
      exact isComplete_intrinsic_closedBall_ten_mul hR H z hzTwo
  obtain ⟨Ω, hΩ, hfour⟩ := hlocal xU
  obtain ⟨r, _hr, t, ht, _hradial, hmem⟩ :=
    exists_common_radial_parameters_in_nhds xU yU γU hγUMin hxyU hΩ
  have hsmall := hfour xU (mem_of_mem_nhds hΩ)
    (γU 0 (t 0)) (hmem 0) (γU 1 (t 1)) (hmem 1) (γU 2 (t 2)) (hmem 2)
  have h01 := hmonotone 0 1 (t 0) (t 1) (ht 0).1 (ht 1).1
  have h12 := hmonotone 1 2 (t 1) (t 2) (ht 1).1 (ht 2).1
  have h20 := hmonotone 2 0 (t 2) (t 0) (ht 2).1 (ht 0).1
  have hsum := (add_le_add (add_le_add h01 h12) h20).trans hsmall
  have hangleEq (i j : Fin 3) :
      nonpositiveCurvatureComparisonAngle (-κ) xU (yU i) (yU j) =
        nonpositiveCurvatureComparisonAngle (-κ) x (y i) (y j) :=
    nonpositiveCurvatureComparisonAngle_eq_of_dist_eq (-κ)
      (hdistEq xU (yU i) hxTwo (hyTwo i))
      (hdistEq xU (yU j) hxTwo (hyTwo j))
      (hdistEq (yU i) (yU j) (hyTwo i) (hyTwo j))
  simpa only [hangleEq] using hsum

/-- **AC36, four-point comparison on an interior ball.**

All complete-ball and strict side-length safeguards of the source-qualified
local Toponogov input are proved above with `D = 5R`.  The conclusion uses
ambient distances.  It includes the source's four-distinct-point assertion;
the collision cases follow from the angle conventions alone.  No global
properness or completeness of the intrinsic open region is assumed. -/
theorem four_point_comparison_on_interior_ball
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {o : X} {R κ : ℝ}
    (hR : 0 < R) (hκ : 0 ≤ κ)
    [LocallyCompactSpace (Metric.ball o (16 * R))]
    [MetricSpace (IntrinsicRegion (Metric.ball o (16 * R)))]
    (H : IntrinsicLengthMetricInput (Metric.ball o (16 * R)))
    (hdim : dimH (Set.univ : Set (IntrinsicRegion (Metric.ball o (16 * R)))) < ⊤)
    (hlocal : HasLocalFourPointLowerComparisonAtCurvature
      (IntrinsicRegion (Metric.ball o (16 * R))) (-κ))
    (hTop : LocalToponogovNonpositiveCurvature
      (Z := IntrinsicRegion (Metric.ball o (16 * R))) κ) :
    HasFourPointLowerComparisonAtCurvatureOn (-κ) (Metric.ball o R) := by
  apply hasFourPointLowerComparisonAtCurvatureOn_of_distinct
  intro x hx y₀ hy₀ y₁ hy₁ y₂ hy₂ hxy₀ hxy₁ hxy₂ _hy₀₁ _hy₁₂ _hy₂₀
  let y : Fin 3 → X := ![y₀, y₁, y₂]
  have hy : ∀ i, y i ∈ Metric.ball o R := by
    intro i
    fin_cases i
    · exact hy₀
    · exact hy₁
    · exact hy₂
  have hxy : ∀ i, x ≠ y i := by
    intro i
    fin_cases i
    · exact hxy₀
    · exact hxy₁
    · exact hxy₂
  simpa [y] using
    four_point_comparison_of_radial_distinct hX hR hκ H hdim hlocal hTop hx y hy hxy

end

end Poincare.Geometrization.Chapter04
