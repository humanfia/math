module

public import Poincare.Geometrization.Chapter03.ProperMidpointGeodesic

@[expose] public section

/-!
# GC blueprint, Chapter 3: uniqueness of proper pointed limits

This file formalizes MC24.  Approximations from a common source are inverted
and composed with the printed radii and errors.  A compact-product argument
then takes a simultaneous limit of the comparison maps and their actual
coverage witnesses.  Retaining both coordinates is what proves surjectivity,
not merely existence of an isometric embedding.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- The source-level error `e_j` printed in MC24. -/
def pointedUniquenessError (j : ℕ) : ℝ :=
  1 / (100 * ((j : ℝ) + 1))

/-- The common source radius `R_j` printed in MC24. -/
def pointedUniquenessSourceRadius (j : ℕ) : ℝ :=
  4 * (j : ℝ) + 4

/-- The comparison error `δ_j = 10 e_j` printed in MC24. -/
def pointedUniquenessTargetError (j : ℕ) : ℝ :=
  10 * pointedUniquenessError j

theorem pointedUniquenessError_pos (j : ℕ) :
    0 < pointedUniquenessError j := by
  unfold pointedUniquenessError
  positivity

theorem pointedUniqueness_ten_error_lt_one {j : ℕ} (hj : 1 ≤ j) :
    10 * pointedUniquenessError j < 1 := by
  have hjreal : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hden : 0 < 100 * ((j : ℝ) + 1) := by positivity
  unfold pointedUniquenessError
  rw [show 10 * (1 / (100 * ((j : ℝ) + 1))) =
      10 / (100 * ((j : ℝ) + 1)) by ring]
  rw [div_lt_one hden]
  nlinarith

theorem pointedUniqueness_twenty_error_lt_one {j : ℕ} (hj : 1 ≤ j) :
    20 * pointedUniquenessError j < 1 := by
  have hjreal : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hden : 0 < 100 * ((j : ℝ) + 1) := by positivity
  unfold pointedUniquenessError
  rw [show 20 * (1 / (100 * ((j : ℝ) + 1))) =
      20 / (100 * ((j : ℝ) + 1)) by ring]
  rw [div_lt_one hden]
  nlinarith

theorem pointedUniqueness_parameters {j : ℕ} (hj : 1 ≤ j) :
    let e := pointedUniquenessError j
    let R := pointedUniquenessSourceRadius j
    0 < R ∧ 0 < e ∧ e < R ∧
      4 * e < 2 * (j : ℝ) + 2 ∧
      2 * (j : ℝ) + 2 + e ≤ R ∧
      2 * (4 * e + e) < (j : ℝ) ∧
      (j : ℝ) ≤ 2 * (j : ℝ) + 2 ∧
      (j : ℝ) + 4 * e ≤ R := by
  dsimp only
  have hjreal : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have he := pointedUniquenessError_pos j
  have h10e := pointedUniqueness_ten_error_lt_one hj
  have he_one : pointedUniquenessError j < 1 := by nlinarith
  constructor
  · unfold pointedUniquenessSourceRadius
    positivity
  constructor
  · exact he
  constructor
  · unfold pointedUniquenessSourceRadius
    nlinarith
  constructor
  · nlinarith
  constructor
  · unfold pointedUniquenessSourceRadius
    nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · unfold pointedUniquenessSourceRadius
    nlinarith

/-- The two eventual convergence statements can be realized at one common
source index for the parameters used in MC24. -/
theorem exists_common_pointedApproximation
    (Z : ℕ → Type*) [∀ n, PseudoMetricSpace (Z n)] (o : ∀ n, Z n)
    (X Y : Type*) [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y] (p : X) (q : Y)
    (hX : PointedGHConverges Z o X p)
    (hY : PointedGHConverges Z o Y q)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ i : ℕ,
      Nonempty (ClosedBallApproximation (o i) p
        (pointedUniquenessSourceRadius j) (pointedUniquenessError j)) ∧
      Nonempty (ClosedBallApproximation (o i) q
        (pointedUniquenessSourceRadius j) (pointedUniquenessError j)) := by
  obtain ⟨hR, he, heR, -⟩ := pointedUniqueness_parameters hj
  have hXA := hX _ hR _ he heR
  have hYA := hY _ hR _ he heR
  exact (hXA.and hYA).exists

/-- Inverting the approximation to the first limit and composing it with the
approximation to the second produces the local comparison maps of MC24. -/
theorem exists_pointedComparisonApproximation
    (Z : ℕ → Type*) [∀ n, PseudoMetricSpace (Z n)] (o : ∀ n, Z n)
    (X Y : Type*) [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y] (p : X) (q : Y)
    (hX : PointedGHConverges Z o X p)
    (hY : PointedGHConverges Z o Y q)
    (j : ℕ) (hj : 1 ≤ j) :
    Nonempty (ClosedBallApproximation p q (j : ℝ)
      (pointedUniquenessTargetError j)) := by
  obtain ⟨hR, he, heR, h4e, hlocalR, hcompError, hjlocal, hcompR⟩ :=
    pointedUniqueness_parameters hj
  obtain ⟨i, ⟨A⟩, ⟨B⟩⟩ :=
    exists_common_pointedApproximation Z o X Y p q hX hY j hj
  let Ainv := A.localInverseApproximation (2 * (j : ℝ) + 2) h4e hlocalR
  let C := Ainv.compose B (j : ℝ) hcompError hjlocal hcompR
  have herror : 2 * (4 * pointedUniquenessError j +
      pointedUniquenessError j) = pointedUniquenessTargetError j := by
    unfold pointedUniquenessTargetError
    ring
  rw [← herror]
  exact ⟨C⟩

/-- A chosen comparison approximation at radius `n+1`. -/
def pointedComparisonApproximation
    (Z : ℕ → Type*) [∀ n, PseudoMetricSpace (Z n)] (o : ∀ n, Z n)
    (X Y : Type*) [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y] (p : X) (q : Y)
    (hX : PointedGHConverges Z o X p)
    (hY : PointedGHConverges Z o Y q) (n : ℕ) :
    ClosedBallApproximation p q ((n + 1 : ℕ) : ℝ)
      (pointedUniquenessTargetError (n + 1)) :=
  Classical.choice (exists_pointedComparisonApproximation Z o X Y p q hX hY
    (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))

/-- The actual coverage witness retained for the surjectivity argument. -/
def comparisonCoveragePreimage
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (y : Y) (hy : y ∈ Metric.closedBall q (R - ε)) :
    Metric.closedBall p R :=
  Classical.choose (C.covers y hy)

theorem comparisonCoveragePreimage_close
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (y : Y) (hy : y ∈ Metric.closedBall q (R - ε)) :
    dist y (C.map (comparisonCoveragePreimage C y hy)) < ε :=
  Classical.choose_spec (C.covers y hy)

/-- Extend a local comparison map to every source point by using the target
basepoint outside its domain.  The codomain records a uniform radial bound. -/
def boundedComparisonForward
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (hε1 : ε < 1) (x : X) : Metric.closedBall q (dist p x + 1) := by
  classical
  by_cases hx : x ∈ Metric.closedBall p R
  · let xs : Metric.closedBall p R := ⟨x, hx⟩
    refine ⟨C.map xs, Metric.mem_closedBall.mpr ?_⟩
    have hrad := C.basepoint_distortion xs
    rw [abs_lt] at hrad
    rw [dist_comm]
    dsimp only [xs] at hrad
    linarith
  · exact ⟨q, Metric.mem_closedBall.mpr (by simp; positivity)⟩

theorem boundedComparisonForward_apply_of_mem
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (hε1 : ε < 1) (x : X) (hx : x ∈ Metric.closedBall p R) :
    (boundedComparisonForward C hε1 x : Y) = C.map ⟨x, hx⟩ := by
  simp [boundedComparisonForward, hx]

theorem boundedComparisonForward_distortion
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (hε1 : ε < 1) (x x' : X)
    (hx : x ∈ Metric.closedBall p R) (hx' : x' ∈ Metric.closedBall p R) :
    |dist (boundedComparisonForward C hε1 x : Y)
        (boundedComparisonForward C hε1 x' : Y) - dist x x'| < ε := by
  simpa only [boundedComparisonForward_apply_of_mem C hε1 x hx,
    boundedComparisonForward_apply_of_mem C hε1 x' hx'] using
      C.distortion ⟨x, hx⟩ ⟨x', hx'⟩

theorem boundedComparisonForward_basepoint
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (hε1 : ε < 1) : (boundedComparisonForward C hε1 p : Y) = q := by
  have hp : p ∈ Metric.closedBall p R :=
    Metric.mem_closedBall.mpr (by
      rw [dist_self]
      exact (C.error_pos.trans C.error_lt_radius).le)
  calc
    (boundedComparisonForward C hε1 p : Y) = C.map ⟨p, hp⟩ :=
      boundedComparisonForward_apply_of_mem C hε1 p hp
    _ = C.map (closedBallCenter p R ε C.error_pos C.error_lt_radius) := by
      congr 1
    _ = q := C.map_basepoint

/-- Extend the chosen coverage preimages to every target point by using the
source basepoint outside the covered target ball. -/
def boundedComparisonBackward
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (h2ε1 : 2 * ε < 1) (y : Y) : Metric.closedBall p (dist q y + 1) := by
  classical
  by_cases hy : y ∈ Metric.closedBall q (R - ε)
  · let xs := comparisonCoveragePreimage C y hy
    refine ⟨(xs : X), Metric.mem_closedBall.mpr ?_⟩
    have hcover := comparisonCoveragePreimage_close C y hy
    have hrad := C.basepoint_distortion xs
    rw [abs_lt] at hrad
    have htri : dist q (C.map xs) ≤ dist q y + dist y (C.map xs) :=
      dist_triangle _ _ _
    rw [dist_comm]
    linarith
  · exact ⟨p, Metric.mem_closedBall.mpr (by simp; positivity)⟩

theorem boundedComparisonBackward_apply_of_mem
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (h2ε1 : 2 * ε < 1) (y : Y)
    (hy : y ∈ Metric.closedBall q (R - ε)) :
    (boundedComparisonBackward C h2ε1 y : X) =
      comparisonCoveragePreimage C y hy := by
  simp [boundedComparisonBackward, hy]

theorem boundedComparisonForward_backward_close
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ} (C : ClosedBallApproximation p q R ε)
    (hε1 : ε < 1) (h2ε1 : 2 * ε < 1) (y : Y)
    (hy : y ∈ Metric.closedBall q (R - ε)) :
    dist y (boundedComparisonForward C hε1
      (boundedComparisonBackward C h2ε1 y : X)) < ε := by
  rw [boundedComparisonBackward_apply_of_mem C h2ε1 y hy]
  rw [boundedComparisonForward_apply_of_mem C hε1 _
    (comparisonCoveragePreimage C y hy).2]
  exact comparisonCoveragePreimage_close C y hy

/-- Every fixed point eventually belongs to the expanding comparison balls. -/
theorem eventually_mem_pointedComparisonBall
    {X : Type*} [PseudoMetricSpace X] (p x : X) :
    ∀ᶠ n in atTop,
      x ∈ Metric.closedBall p (((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (dist x p)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Metric.mem_closedBall]
  exact hN.trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))

/-- Every fixed target point eventually lies in the covered smaller ball. -/
theorem eventually_mem_pointedComparisonTargetBall
    {Y : Type*} [PseudoMetricSpace Y] (q y : Y) :
    ∀ᶠ n in atTop,
      y ∈ Metric.closedBall q
        (((n + 1 : ℕ) : ℝ) - pointedUniquenessTargetError (n + 1)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (dist y q)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Metric.mem_closedBall]
  have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have herr := pointedUniqueness_ten_error_lt_one
    (j := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  rw [pointedUniquenessTargetError, Nat.cast_add, Nat.cast_one]
  linarith

theorem tendsto_pointedUniquenessTargetError :
    Tendsto (fun n : ℕ ↦ pointedUniquenessTargetError (n + 1))
      atTop (nhds 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h' := h.const_mul (1 / 10 : ℝ)
  have heq : (fun n : ℕ ↦ (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) + 1))) =ᶠ[atTop]
      (fun n : ℕ ↦ pointedUniquenessTargetError (n + 1)) :=
    Eventually.of_forall fun n ↦ by
      simp [pointedUniquenessTargetError, pointedUniquenessError]
      ring
  simpa only [mul_zero] using h'.congr' heq

/-- **MC24, proper pointed limits are isometric.**

If one pointed sequence converges to two proper metric spaces, there is a
surjective distance-preserving map between the limits carrying basepoint to
basepoint.  No completeness, properness, or length-space hypothesis is placed
on the source spaces. -/
theorem proper_pointed_limits_isometric
    (Z : ℕ → Type*) [∀ n, PseudoMetricSpace (Z n)] (o : ∀ n, Z n)
    (X Y : Type*) [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] (p : X) (q : Y)
    (hX : PointedGHConverges Z o X p)
    (hY : PointedGHConverges Z o Y q) :
    ∃ F : X → Y, IsPointedIsometry p q F := by
  let C (n : ℕ) := pointedComparisonApproximation Z o X Y p q hX hY n
  have hε1 (n : ℕ) : pointedUniquenessTargetError (n + 1) < 1 := by
    exact pointedUniqueness_ten_error_lt_one
      (Nat.succ_le_succ (Nat.zero_le n))
  have h2ε1 (n : ℕ) : 2 * pointedUniquenessTargetError (n + 1) < 1 := by
    have h := pointedUniqueness_twenty_error_lt_one
      (j := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    unfold pointedUniquenessTargetError
    nlinarith
  let f : ℕ → (∀ x : X, Metric.closedBall q (dist p x + 1)) := fun n x ↦
    boundedComparisonForward (C n) (hε1 n) x
  let g : ℕ → (∀ y : Y, Metric.closedBall p (dist q y + 1)) := fun n y ↦
    boundedComparisonBackward (C n) (h2ε1 n) y
  let P := (∀ x : X, Metric.closedBall q (dist p x + 1)) ×
    (∀ y : Y, Metric.closedBall p (dist q y + 1))
  let u : ℕ → P := fun n ↦ ⟨f n, g n⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hUle : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let L : P := (U.map u).lim
  have hu : Tendsto u (↑U : Filter ℕ) (nhds L) := by
    change Filter.map u (↑U : Filter ℕ) ≤ nhds L
    rw [← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim (U.map u)
  have hf_sub (x : X) :
      Tendsto (fun n ↦ f n x) (↑U : Filter ℕ) (nhds (L.1 x)) := by
    have hfst : Tendsto (fun n ↦ (u n).1) (↑U : Filter ℕ) (nhds L.1) :=
      (continuous_fst.tendsto L).comp hu
    exact tendsto_pi_nhds.1 hfst x
  have hg_sub (y : Y) :
      Tendsto (fun n ↦ g n y) (↑U : Filter ℕ) (nhds (L.2 y)) := by
    have hsnd : Tendsto (fun n ↦ (u n).2) (↑U : Filter ℕ) (nhds L.2) :=
      (continuous_snd.tendsto L).comp hu
    exact tendsto_pi_nhds.1 hsnd y
  have hf (x : X) :
      Tendsto (fun n ↦ (f n x : Y)) (↑U : Filter ℕ) (nhds (L.1 x : Y)) :=
    (continuous_subtype_val.tendsto (L.1 x)).comp (hf_sub x)
  have hg (y : Y) :
      Tendsto (fun n ↦ (g n y : X)) (↑U : Filter ℕ) (nhds (L.2 y : X)) :=
    (continuous_subtype_val.tendsto (L.2 y)).comp (hg_sub y)
  have hδ : Tendsto (fun n : ℕ ↦ pointedUniquenessTargetError (n + 1))
      (↑U : Filter ℕ) (nhds 0) :=
    tendsto_pointedUniquenessTargetError.mono_left hUle
  let F : X → Y := fun x ↦ (L.1 x : Y)
  let G : Y → X := fun y ↦ (L.2 y : X)
  have hFdist (x x' : X) : dist (F x) (F x') = dist x x' := by
    have habs : Tendsto
        (fun n ↦ |dist (f n x : Y) (f n x' : Y) - dist x x'|)
        (↑U : Filter ℕ)
        (nhds |dist (F x) (F x') - dist x x'|) := by
      exact (((hf x).dist (hf x')).sub_const (dist x x')).abs
    have heventTop : ∀ᶠ n in atTop,
        |dist (f n x : Y) (f n x' : Y) - dist x x'| ≤
          pointedUniquenessTargetError (n + 1) := by
      filter_upwards [eventually_mem_pointedComparisonBall p x,
        eventually_mem_pointedComparisonBall p x'] with n hxn hx'n
      exact (boundedComparisonForward_distortion (C n) (hε1 n)
        x x' hxn hx'n).le
    have hle : |dist (F x) (F x') - dist x x'| ≤ 0 :=
      le_of_tendsto_of_tendsto habs hδ (hUle heventTop)
    have hz : |dist (F x) (F x') - dist x x'| = 0 :=
      le_antisymm hle (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  have hFisometry : Isometry F := Isometry.of_dist_eq hFdist
  have hFbase : F p = q := by
    have hconst : Tendsto (fun _ : ℕ ↦ q) (↑U : Filter ℕ) (nhds q) :=
      tendsto_const_nhds
    have hfp : Tendsto (fun n ↦ (f n p : Y)) (↑U : Filter ℕ) (nhds q) := by
      apply hconst.congr'
      exact Eventually.of_forall fun n ↦ by
        exact (boundedComparisonForward_basepoint (C n) (hε1 n)).symm
    exact tendsto_nhds_unique (hf p) hfp
  have hFG (y : Y) : F (G y) = y := by
    have hmoveY : Tendsto (fun n ↦ (f n (g n y : X) : Y))
        (↑U : Filter ℕ) (nhds y) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have herr : ∀ᶠ n in (↑U : Filter ℕ),
          pointedUniquenessTargetError (n + 1) < ε :=
        (tendsto_order.1 hδ).2 ε hε
      have hyTop := eventually_mem_pointedComparisonTargetBall q y
      filter_upwards [hUle hyTop, herr] with n hyn hnerr
      have hclose := (boundedComparisonForward_backward_close (C n) (hε1 n)
        (h2ε1 n) y hyn).trans hnerr
      rw [dist_comm] at hclose
      simpa only [f, g] using hclose
    have hmoveF : Tendsto (fun n ↦ (f n (g n y : X) : Y))
        (↑U : Filter ℕ) (nhds (F (G y))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hgclose := (Metric.tendsto_nhds.1 (hg y)) (ε / 3) (by positivity)
      have hfclose := (Metric.tendsto_nhds.1 (hf (G y))) (ε / 3) (by positivity)
      have herr : ∀ᶠ n in (↑U : Filter ℕ),
          pointedUniquenessTargetError (n + 1) < ε / 3 :=
        (tendsto_order.1 hδ).2 (ε / 3) (by positivity)
      have hyTop := eventually_mem_pointedComparisonTargetBall q y
      have hGyTop := eventually_mem_pointedComparisonBall p (G y)
      filter_upwards [hgclose, hfclose, herr, hUle hyTop, hUle hGyTop] with
        n hgn hfn hnerr hyn hGyn
      have hgnmem : (g n y : X) ∈
          Metric.closedBall p (((n + 1 : ℕ) : ℝ)) := by
        rw [boundedComparisonBackward_apply_of_mem (C n) (h2ε1 n) y hyn]
        exact (comparisonCoveragePreimage (C n) y hyn).2
      have hdistort := boundedComparisonForward_distortion (C n) (hε1 n)
        (g n y : X) (G y) hgnmem hGyn
      rw [abs_lt] at hdistort
      have htri : dist (f n (g n y : X) : Y) (F (G y)) ≤
          dist (f n (g n y : X) : Y) (f n (G y) : Y) +
            dist (f n (G y) : Y) (F (G y)) := dist_triangle _ _ _
      linarith
    exact tendsto_nhds_unique hmoveF hmoveY
  refine ⟨F, ⟨⟨hFisometry, ?_⟩, hFbase⟩⟩
  intro y
  exact ⟨G y, hFG y⟩

end

end Poincare.Geometrization.Chapter03
