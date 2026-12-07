module

public import Poincare.Geometrization.Chapter04.FiniteRankChart
public import Poincare.Geometrization.Chapter04.FinitePackingTransport
public import Poincare.Geometrization.Chapter04.ZeroDimensional
public import Poincare.Geometrization.Chapter04.EuclideanChartPacking
public import Poincare.Geometrization.Chapter04.PolynomialRoughDimension

@[expose] public section

/-!
# GC blueprint, Chapter 4: production of local finite rough dimension

The geometric part of AC33 reduces packings of a bounded neighborhood of
an arbitrary point to packings of one finite-rank chart ball.  When the
chart is centered elsewhere, AC32 supplies the reduction through
almost-short paths.  No compactness or minimizing geodesic is assumed.
-/

open Set Topology
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A positive-radius ball in a nontrivial length space cannot have a
natural-number Hausdorff bound below one.  This is exactly the AC18 branch
needed before invoking AC28. -/
theorem one_le_of_dimH_ball_le
    {X : Type*} [MetricSpace X] [Nontrivial X]
    (hX : IsMetricLengthSpace X) {p : X} {s : ℝ} (hs : 0 < s)
    {n : ℕ} (hdim : dimH (Metric.ball p s) ≤ (n : ℝ≥0∞)) :
    1 ≤ n := by
  by_contra hn
  have hnzero : n = 0 := by omega
  have hdimlt : dimH (Metric.ball p s) < 1 := by
    have hdimzero : dimH (Metric.ball p s) ≤ 0 := by simpa [hnzero] using hdim
    exact hdimzero.trans_lt (by norm_num)
  have hsub : Subsingleton X := subsingleton_of_dimH_ball_lt_one hX p hs hdimlt
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (hsub.elim x y)

/-- The local geometric reduction in AC33.  Every point of an open common
comparison region has a ball neighborhood whose packing function is
controlled by one positive rescaling of the packing function of a chart
ball in that region.  The rescaling and radius are allowed to depend on
the point and on the chart. -/
theorem exists_ball_packing_reduction_to_chart
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X)
    {Ω : Set X} (hΩopen : IsOpen Ω)
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    {n : ℕ} {L : ℝ} (C : FiniteRankChart X Ω Ω n L)
    {p : X} (hpΩ : p ∈ Ω) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ Metric.ball p r ⊆ Ω ∧
      ∀ ε : ℝ, 0 < ε →
        roughPackingNumber (Metric.ball p r) ε ≤
          roughPackingNumber (Metric.ball C.center C.radius) (c * ε) := by
  by_cases hcenter : C.center = p
  · refine ⟨C.radius, 1, C.radius_pos, by norm_num, ?_, ?_⟩
    · simpa only [hcenter] using C.ball_subset_open
    · intro ε _hε
      simp only [hcenter, one_mul, le_refl]
  · obtain ⟨s, hs, hsΩ⟩ := Metric.mem_nhds_iff.mp (hΩopen.mem_nhds hpΩ)
    have hdist : 0 < dist C.center p := dist_pos.mpr hcenter
    let r : ℝ := min (s / 2) (dist C.center p / 4)
    have hr : 0 < r := by
      exact lt_min (by positivity) (by positivity)
    have hrs : r ≤ s := by
      have hmin : r ≤ s / 2 := min_le_left _ _
      linarith
    have hrhalf : r < dist C.center p / 2 := by
      have hmin : r ≤ dist C.center p / 4 := min_le_right _ _
      linarith
    have hrΩ : Metric.ball p r ⊆ Ω :=
      (Metric.ball_subset_ball hrs).trans hsΩ
    let a : ℝ := dist C.center p - r
    let D : ℝ := dist C.center p + r
    have ha : 0 < a := by dsimp [a]; linarith
    have haD : a ≤ D := by dsimp [a, D]; linarith
    have hD : 0 < D := ha.trans_le haD
    let t : ℝ := min (1 / 2) (C.radius / (2 * D))
    have ht0 : 0 < t :=
      lt_min (by norm_num) (div_pos C.radius_pos (by positivity))
    have ht1 : t < 1 := by
      have hmin : t ≤ 1 / 2 := min_le_left _ _
      linarith
    have htD : t * D ≤ C.radius / 2 := by
      calc
        t * D ≤ (C.radius / (2 * D)) * D :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
        _ = C.radius / 2 := by field_simp
    have htDρ : t * D < C.radius := by linarith [C.radius_pos]
    have hW : Metric.ball p r ⊆
        Ω ∩ {x | a ≤ dist C.center x ∧ dist C.center x ≤ D} := by
      intro x hx
      refine ⟨hrΩ hx, ?_, ?_⟩
      · have hxp : dist x p < r := Metric.mem_ball.mp hx
        have htriangle := dist_triangle C.center x p
        dsimp [a]
        linarith
      · have hpx : dist p x < r := by
          simpa only [dist_comm] using Metric.mem_ball.mp hx
        have htriangle := dist_triangle C.center p x
        dsimp [D]
        linarith
    refine ⟨r, (t * D / Real.sinh D) / 2, hr,
      div_pos (finite_radial_factor_pos hD ht0) (by norm_num), hrΩ, ?_⟩
    intro ε hε
    exact finite_packing_transport_through_almost_short_paths
      hX hfour C.center_mem_open C.ball_subset_open hW C.radius_pos
      ha haD ht0 ht1 htDρ hε

/-- The centered AC28 chart satisfies the Euclidean grid packing bound.
Only its quantitative lower bound and its centered upper bound are used. -/
theorem FiniteRankChart.roughPackingNumber_le
    {X : Type*} [MetricSpace X] {Ω O : Set X} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart X Ω O n L) (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) :
    roughPackingNumber (Metric.ball C.center C.radius) ε ≤
      ((1 + Nat.ceil
        (4 * (L * C.radius) * L * Real.sqrt C.rank / ε)) ^ C.rank : ℝ≥0∞) := by
  apply roughPackingNumber_le_of_bounded_euclidean_chart C.one_le_rank
    (mul_nonneg hL.le C.radius_pos.le) hL hε C.toFun
  · intro x
    calc
      ‖C.toFun x‖ = dist (C.toFun x)
          (C.toFun ⟨C.center, Metric.mem_ball_self C.radius_pos⟩) := by
        rw [C.map_center, dist_zero_right]
      _ ≤ L * dist (x : X) C.center := C.upper_bound _ _
      _ ≤ L * C.radius :=
        mul_le_mul_of_nonneg_left (Metric.mem_ball.mp x.2).le hL.le
  · exact C.lower_bound

/-- The geometric and Euclidean parts of AC33 combined.  Its remaining
analytic consequence is the decay of rough volume above the integer
exponent `C.rank`. -/
theorem exists_ball_polynomial_packing_of_chart
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X)
    {Ω : Set X} (hΩopen : IsOpen Ω)
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    {n : ℕ} {L : ℝ} (C : FiniteRankChart X Ω Ω n L) (hL : 0 < L)
    {p : X} (hpΩ : p ∈ Ω) :
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ Metric.ball p r ⊆ Ω ∧
      ∀ ε : ℝ, 0 < ε →
        roughPackingNumber (Metric.ball p r) ε ≤
          ((1 + Nat.ceil (A / ε)) ^ C.rank : ℝ≥0∞) := by
  obtain ⟨r, c, hr, hc, hrΩ, hpacking⟩ :=
    exists_ball_packing_reduction_to_chart hX hΩopen hfour C hpΩ
  let A : ℝ := (4 * (L * C.radius) * L * Real.sqrt C.rank) / c
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hρ : 0 < C.radius := C.radius_pos
    positivity
  refine ⟨r, A, hr, hA, hrΩ, ?_⟩
  intro ε hε
  have hquotient :
      4 * (L * C.radius) * L * Real.sqrt C.rank / (c * ε) = A / ε := by
    dsimp only [A]
    rw [div_div]
  exact (hpacking ε hε).trans
    (by simpa only [hquotient] using C.roughPackingNumber_le hL (mul_pos hc hε))

/-- The quantitative conclusion of AC33: each point admits a positive
ball whose rough dimension is bounded by the original local Hausdorff
dimension bound.  The radius is not asserted to be uniform in the point
or in the metric space. -/
theorem exists_ball_roughDimension_le
    {X : Type*} [MetricSpace X] {n : ℕ}
    (hcomplete : IsLocallyCompleteMetricSpace X)
    (hX : IsMetricLengthSpace X)
    (hcurv : HasLocalFourPointLowerComparisonAtMinusOne X)
    (hdim : HasLocalHausdorffDimensionAtMost X n) (p : X) :
    ∃ r : ℝ, 0 < r ∧ roughDimension (Metric.ball p r) ≤ (n : ℝ≥0∞) := by
  classical
  rcases subsingleton_or_nontrivial X with hsub | hnontrivial
  · let _ : Subsingleton X := hsub
    refine ⟨1, by norm_num, ?_⟩
    rw [roughDimension_eq_zero_of_subsingleton]
    exact zero_le
  · let _ : Nontrivial X := hnontrivial
    obtain ⟨V, hVp, hVfour⟩ := hcurv p
    obtain ⟨U, hUp, hUdim⟩ := hdim p
    obtain ⟨s, hs, hsVU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hVp hUp)
    have hfour : HasFourPointLowerComparisonAtMinusOneOn (Metric.ball p s) := by
      intro q hq x hx y hy z hz
      exact hVfour q (hsVU hq).1 x (hsVU hx).1 y (hsVU hy).1 z (hsVU hz).1
    have hdimBall : dimH (Metric.ball p s) ≤ (n : ℝ≥0∞) :=
      (dimH_mono (fun _ hx ↦ (hsVU hx).2)).trans hUdim
    have hn : 1 ≤ n := one_le_of_dimH_ball_le hX hs hdimBall
    obtain ⟨C⟩ := chart_in_every_comparison_neighborhood hX hcomplete
      Metric.isOpen_ball ⟨p, Metric.mem_ball_self hs⟩ (Subset.refl _)
      hfour hn hdimBall
    obtain ⟨r, A, hr, hA, _hrΩ, hpacking⟩ :=
      exists_ball_polynomial_packing_of_chart hX Metric.isOpen_ball hfour C
        (finiteRankDistortion_pos n) (Metric.mem_ball_self hs)
    refine ⟨r, hr, ?_⟩
    have hrough : roughDimension (Metric.ball p r) ≤ (C.rank : ℝ≥0∞) := by
      apply roughDimension_le_of_ceil_packing hA
      intro ε hε _hεone
      simpa only [Nat.cast_add, Nat.cast_one] using hpacking ε hε
    exact hrough.trans (by exact_mod_cast C.rank_le_dimension)

/-- **AC33, local rough dimension is produced.**  This discharges the
exact AC16 producer contract from local completeness, the length-space
property, local curvature `-1` comparison, and a finite local Hausdorff
bound.  Neither local compactness nor minimizing geodesics are inputs. -/
theorem local_rough_dimension_is_produced
    {X : Type*} [MetricSpace X] {n : ℕ} : LocalRoughDimensionProducer X n := by
  intro hcomplete hX hcurv hdim p
  obtain ⟨r, hr, hrough⟩ := exists_ball_roughDimension_le hcomplete hX hcurv hdim p
  exact ⟨Metric.ball p r, Metric.ball_mem_nhds p hr, Metric.isBounded_ball,
    hrough.trans_lt (by simp)⟩

end

end Poincare.Geometrization.Chapter04
