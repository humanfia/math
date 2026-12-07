module

public import Poincare.Geometrization.Chapter03.PointedApproximation

@[expose] public section

/-!
# GC blueprint, Chapter 4: finite-configuration domain bounds

These are the finite-maximum and domain calculations used in AC34.  The
maximum includes `1`, so it is positive even for an empty label type.  A
radius buffer of two puts every target point inside the coverage ball and
every sufficiently close covering witness inside the open source ball.
The approximation map is not assumed continuous.
-/

open Set
open scoped NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- The source's `max {1, d(q,y₀), …, d(q,yₘ)}`, defined for an arbitrary
finite family, including the empty family. -/
def finiteConfigurationScale
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y) : ℝ :=
  max 1 ((Finset.univ.sup fun i ↦ nndist q (y i) : ℝ≥0) : ℝ)

/-- The two-unit padded radius in AC34. -/
def finiteConfigurationRadius
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y) : ℝ :=
  finiteConfigurationScale q y + 2

theorem one_le_finiteConfigurationScale
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y) :
    1 ≤ finiteConfigurationScale q y :=
  le_max_left _ _

theorem dist_le_finiteConfigurationScale
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    (i : ι) : dist q (y i) ≤ finiteConfigurationScale q y := by
  have h : nndist q (y i) ≤ Finset.univ.sup (fun j ↦ nndist q (y j)) :=
    Finset.le_sup (f := fun j ↦ nndist q (y j)) (Finset.mem_univ i)
  have hreal : dist q (y i) ≤
      ((Finset.univ.sup fun j ↦ nndist q (y j) : ℝ≥0) : ℝ) := by
    exact_mod_cast h
  exact hreal.trans (le_max_right _ _)

/-- The defined scale is the least upper bound of one and all radial
distances, rather than merely an unspecified finite bound. -/
theorem finiteConfigurationScale_le_iff
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    {M : ℝ} :
    finiteConfigurationScale q y ≤ M ↔ 1 ≤ M ∧ ∀ i, dist q (y i) ≤ M := by
  constructor
  · intro h
    exact ⟨(one_le_finiteConfigurationScale q y).trans h,
      fun i ↦ (dist_le_finiteConfigurationScale q y i).trans h⟩
  · rintro ⟨hM, hy⟩
    apply max_le hM
    have hMzero : 0 ≤ M := by linarith
    have h : Finset.univ.sup (fun i ↦ nndist q (y i)) ≤ (⟨M, hMzero⟩ : ℝ≥0) := by
      apply Finset.sup_le
      intro i _hi
      exact_mod_cast hy i
    exact_mod_cast h

theorem finiteConfigurationScale_pos
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y) :
    0 < finiteConfigurationScale q y :=
  lt_of_lt_of_le zero_lt_one (one_le_finiteConfigurationScale q y)

theorem finiteConfigurationRadius_pos
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y) :
    0 < finiteConfigurationRadius q y := by
  unfold finiteConfigurationRadius
  linarith [finiteConfigurationScale_pos q y]

/-- Every label has a canonical representative in the closed ball of the
unpadded maximum radius, suitable for `localQuasiInversePoint`. -/
def finiteConfigurationTargetPoint
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    (i : ι) : Metric.closedBall q (finiteConfigurationScale q y) :=
  ⟨y i, Metric.mem_closedBall.mpr (by
    rw [dist_comm]
    exact dist_le_finiteConfigurationScale q y i)⟩

@[simp] theorem coe_finiteConfigurationTargetPoint
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    (i : ι) : (finiteConfigurationTargetPoint q y i : Y) = y i := rfl

/-- The padded radius meets the domain requirement of the local
quasi-inverse at the maximum target radius. -/
theorem finiteConfigurationScale_add_error_le_radius
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    {ε : ℝ} (hεquarter : ε < 1 / 4) :
    finiteConfigurationScale q y + ε ≤ finiteConfigurationRadius q y := by
  unfold finiteConfigurationRadius
  linarith

/-- Every finite-family target lies in the actual coverage region. -/
theorem finiteConfiguration_mem_target_closedBall
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    {ε : ℝ} (hεquarter : ε < 1 / 4) (i : ι) :
    y i ∈ Metric.closedBall q (finiteConfigurationRadius q y - ε) := by
  rw [Metric.mem_closedBall, dist_comm]
  have hi := dist_le_finiteConfigurationScale q y i
  have hr := finiteConfigurationScale_add_error_le_radius q y hεquarter
  linarith

/-- Two error terms still leave strict room inside the padded radius. -/
theorem finiteConfigurationScale_add_two_error_lt_radius
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    {ε : ℝ} (hεquarter : ε < 1 / 4) :
    finiteConfigurationScale q y + 2 * ε < finiteConfigurationRadius q y := by
  unfold finiteConfigurationRadius
  linarith

/-- The printed upper radius bound for each lifted target in AC34. -/
theorem finiteConfiguration_dist_add_two_error_lt_radius
    {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y] (q : Y) (y : ι → Y)
    {ε : ℝ} (hεquarter : ε < 1 / 4) (i : ι) :
    dist q (y i) + 2 * ε < finiteConfigurationRadius q y := by
  have hi := dist_le_finiteConfigurationScale q y i
  have hr := finiteConfigurationScale_add_two_error_lt_radius q y hεquarter
  linarith

end

end Poincare.Geometrization.Chapter04

namespace Poincare.Geometrization.Chapter03.ClosedBallApproximation

/-- Any coverage witness, not just the chosen quasi-inverse, satisfies the
strict radial estimate obtained from exact basepoint preservation. -/
theorem coveringWitness_radius_lt
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (A : ClosedBallApproximation p q R ε)
    (z : Metric.closedBall p R) (y : Y) (hclose : dist (A.map z) y < ε) :
    dist p (z : X) < dist q y + 2 * ε := by
  have hradial := abs_lt.mp (A.basepoint_distortion z)
  have htriangle := dist_triangle q y (A.map z)
  rw [dist_comm y (A.map z)] at htriangle
  linarith

/-- A radius bound on the target places its coverage witness in an actual
open source ball, despite the approximation having a closed-ball domain. -/
theorem coveringWitness_mem_ball
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε r : ℝ} (A : ClosedBallApproximation p q R ε)
    (z : Metric.closedBall p R) (y : Y) (hclose : dist (A.map z) y < ε)
    (hr : dist q y + 2 * ε ≤ r) : (z : X) ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_comm]
  exact (A.coveringWitness_radius_lt z y hclose).trans_le hr

end Poincare.Geometrization.Chapter03.ClosedBallApproximation
