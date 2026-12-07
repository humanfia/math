module

public import Poincare.Geometrization.Chapter03.ScaleRecenter

@[expose] public section

/-!
# GC blueprint, Chapter 3: pointed convergence conventions

This file starts MC11.  It defines the source's all-radii pointed
Gromov--Hausdorff convergence and proves that the open-ball and closed-ball
versions give the same eventual convergence notion.  The quantitative
conversions retain their maps and covering witnesses.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- Pointed Gromov--Hausdorff convergence in the closed-ball convention of
the source: every fixed admissible radius and error has approximation data
on a tail of the sequence. -/
def PointedGHConverges
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (p : ∀ n, X n)
    (Y : Type*) [PseudoMetricSpace Y] [CompleteSpace Y] (q : Y) : Prop :=
  ∀ R, 0 < R → ∀ ε, 0 < ε → ε < R →
    ∀ᶠ n in atTop, Nonempty (ClosedBallApproximation (p n) q R ε)

/-- The center as a point of its open ball. -/
def openBallCenter
    {X : Type*} [PseudoMetricSpace X] (p : X) (R ε : ℝ)
    (hε : 0 < ε) (hεR : ε < R) : Metric.ball p R :=
  ⟨p, Metric.mem_ball_self (hε.trans hεR)⟩

/-- The open-ball version of the source's pointed approximation predicate. -/
structure OpenBallApproximation
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) (R ε : ℝ) where
  error_pos : 0 < ε
  error_lt_radius : ε < R
  map : Metric.ball p R → Y
  map_basepoint : map (openBallCenter p R ε error_pos error_lt_radius) = q
  distortion : ∀ x x',
    |dist (map x) (map x') - dist (x : X) (x' : X)| < ε
  covers : ∀ y ∈ Metric.ball q (R - ε),
    ∃ x : Metric.ball p R, dist y (map x) < ε

namespace ClosedBallApproximation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {p : X} {q : Y} {R ε ε' : ℝ}

/-- Increasing the allowed error preserves approximation data, provided the
new error is still smaller than the radius. -/
def enlargeError
    (C : ClosedBallApproximation p q R ε)
    (hεε' : ε < ε') (hε'R : ε' < R) :
    ClosedBallApproximation p q R ε' where
  error_pos := C.error_pos.trans hεε'
  error_lt_radius := hε'R
  map := C.map
  map_basepoint := by
    change C.map _ = q
    rw [show closedBallCenter p R ε' (C.error_pos.trans hεε') hε'R =
        closedBallCenter p R ε C.error_pos C.error_lt_radius by
      apply Subtype.ext
      rfl]
    exact C.map_basepoint
  distortion x x' := (C.distortion x x').trans hεε'
  covers y hy := by
    have hyC : y ∈ Metric.closedBall q (R - ε) := by
      rw [Metric.mem_closedBall] at hy ⊢
      linarith
    obtain ⟨x, hx⟩ := C.covers y hyC
    exact ⟨x, hx.trans hεε'⟩

/-- Restrict a closed-ball approximation to an open ball.  The smaller
radius and doubled error force every old covering witness into the new open
source ball. -/
def toOpen
    (C : ClosedBallApproximation p q R ε)
    (s : ℝ) (h2εs : 2 * ε < s) (hsR : s ≤ R) :
    OpenBallApproximation p q s (2 * ε) where
  error_pos := mul_pos (by norm_num) C.error_pos
  error_lt_radius := h2εs
  map x := C.map ⟨(x : X), (Metric.mem_ball.mp x.2).le.trans hsR⟩
  map_basepoint := by
    change C.map _ = q
    rw [show (⟨(openBallCenter p s (2 * ε)
          (mul_pos (by norm_num) C.error_pos) h2εs : X),
          (Metric.mem_ball.mp (openBallCenter p s (2 * ε)
            (mul_pos (by norm_num) C.error_pos) h2εs).2).le.trans hsR⟩ :
          Metric.closedBall p R) =
        closedBallCenter p R ε C.error_pos C.error_lt_radius by
      apply Subtype.ext
      rfl]
    exact C.map_basepoint
  distortion x x' := by
    exact (C.distortion
      ⟨(x : X), (Metric.mem_ball.mp x.2).le.trans hsR⟩
      ⟨(x' : X), (Metric.mem_ball.mp x'.2).le.trans hsR⟩).trans
        (by linarith [C.error_pos])
  covers y hy := by
    have hyC : y ∈ Metric.closedBall q (R - ε) := by
      rw [Metric.mem_closedBall]
      have hy' := Metric.mem_ball.mp hy
      exact hy'.le.trans (by linarith [C.error_pos])
    obtain ⟨x, hyx⟩ := C.covers y hyC
    have hrad := C.basepoint_distortion x
    rw [abs_lt] at hrad
    have hqy : dist q y < s - 2 * ε := by
      simpa only [dist_comm] using Metric.mem_ball.mp hy
    have hqfx : dist q (C.map x) ≤ dist q y + dist y (C.map x) :=
      dist_triangle _ _ _
    have hxlt : dist (x : X) p < s := by
      rw [dist_comm]
      linarith
    let xs : Metric.ball p s := ⟨(x : X), Metric.mem_ball.mpr hxlt⟩
    refine ⟨xs, ?_⟩
    simpa only [xs] using hyx.trans (by linarith [C.error_pos])

end ClosedBallApproximation

namespace OpenBallApproximation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {p : X} {q : Y} {R ε : ℝ}

theorem basepoint_distortion (A : OpenBallApproximation p q R ε)
    (x : Metric.ball p R) :
    |dist q (A.map x) - dist p (x : X)| < ε := by
  have h := A.distortion (openBallCenter p R ε A.error_pos A.error_lt_radius) x
  rw [A.map_basepoint] at h
  simpa only [openBallCenter] using h

/-- Restrict an open-ball approximation to a closed ball.  The quantitative
witness estimate is the same as in the closed-to-open direction. -/
def toClosed
    (A : OpenBallApproximation p q R ε)
    (s : ℝ) (h2εs : 2 * ε < s) (hsR : s < R) :
    ClosedBallApproximation p q s (2 * ε) where
  error_pos := mul_pos (by norm_num) A.error_pos
  error_lt_radius := h2εs
  map x := A.map ⟨(x : X), (Metric.mem_closedBall.mp x.2).trans_lt hsR⟩
  map_basepoint := by
    change A.map _ = q
    rw [show (⟨(closedBallCenter p s (2 * ε)
          (mul_pos (by norm_num) A.error_pos) h2εs : X),
          (Metric.mem_closedBall.mp (closedBallCenter p s (2 * ε)
            (mul_pos (by norm_num) A.error_pos) h2εs).2).trans_lt hsR⟩ :
          Metric.ball p R) = openBallCenter p R ε A.error_pos A.error_lt_radius by
      apply Subtype.ext
      rfl]
    exact A.map_basepoint
  distortion x x' := by
    exact (A.distortion
      ⟨(x : X), (Metric.mem_closedBall.mp x.2).trans_lt hsR⟩
      ⟨(x' : X), (Metric.mem_closedBall.mp x'.2).trans_lt hsR⟩).trans
        (by linarith [A.error_pos])
  covers y hy := by
    have hyA : y ∈ Metric.ball q (R - ε) := by
      rw [Metric.mem_ball]
      have hy' := Metric.mem_closedBall.mp hy
      exact hy'.trans_lt (by linarith [A.error_pos])
    obtain ⟨x, hyx⟩ := A.covers y hyA
    have hrad := A.basepoint_distortion x
    rw [abs_lt] at hrad
    have hqy : dist q y ≤ s - 2 * ε := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp hy
    have hqfx : dist q (A.map x) ≤ dist q y + dist y (A.map x) :=
      dist_triangle _ _ _
    have hxlt : dist (x : X) p < s := by
      rw [dist_comm]
      linarith
    let xs : Metric.closedBall p s :=
      ⟨(x : X), Metric.mem_closedBall.mpr hxlt.le⟩
    refine ⟨xs, ?_⟩
    simpa only [xs] using hyx.trans (by linarith [A.error_pos])

end OpenBallApproximation

/-- Pointed convergence using open source and target balls. -/
def OpenPointedGHConverges
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (p : ∀ n, X n)
    (Y : Type*) [PseudoMetricSpace Y] [CompleteSpace Y] (q : Y) : Prop :=
  ∀ R, 0 < R → ∀ ε, 0 < ε → ε < R →
    ∀ᶠ n in atTop, Nonempty (OpenBallApproximation (p n) q R ε)

/-- The open- and closed-ball conventions define the same eventual pointed
convergence.  No fixed-error predicates are identified. -/
theorem pointedGHConverges_iff_open
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (p : ∀ n, X n)
    (Y : Type*) [PseudoMetricSpace Y] [CompleteSpace Y] (q : Y) :
    PointedGHConverges X p Y q ↔ OpenPointedGHConverges X p Y q := by
  constructor
  · intro h R hR ε hε hεR
    have hR' : 0 < R + 1 := by linarith
    have hε' : 0 < ε / 2 := by linarith
    have hεR' : ε / 2 < R + 1 := by linarith
    filter_upwards [h (R + 1) hR' (ε / 2) hε' hεR'] with n hn
    obtain ⟨C⟩ := hn
    have h2 : 2 * (ε / 2) < R := by linarith
    have hRR' : R ≤ R + 1 := by linarith
    convert (show Nonempty (OpenBallApproximation (p n) q R (2 * (ε / 2))) from
      ⟨C.toOpen R h2 hRR'⟩) using 1 <;> ring
  · intro h R hR ε hε hεR
    have hR' : 0 < R + 1 := by linarith
    have hε' : 0 < ε / 2 := by linarith
    have hεR' : ε / 2 < R + 1 := by linarith
    filter_upwards [h (R + 1) hR' (ε / 2) hε' hεR'] with n hn
    obtain ⟨A⟩ := hn
    have h2 : 2 * (ε / 2) < R := by linarith
    have hRR' : R < R + 1 := by linarith
    convert (show Nonempty (ClosedBallApproximation (p n) q R (2 * (ε / 2))) from
      ⟨A.toClosed R h2 hRR'⟩) using 1 <;> ring

/-- A whole-space pointed Kleiner--Lott approximation.  Its density clause
uses distance to the image of the tested source ball, so it does not assume
that an infimum is attained. -/
structure KleinerLottApproximation
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) (δ : ℝ) where
  parameter_pos : 0 < δ
  parameter_lt_one : δ < 1
  map : X → Y
  map_basepoint : map p = q
  distortion : ∀ x ∈ Metric.ball p δ⁻¹, ∀ x' ∈ Metric.ball p δ⁻¹,
    |dist (map x) (map x') - dist x x'| ≤ δ
  dense : ∀ y ∈ Metric.ball q (δ⁻¹ - δ),
    Metric.infDist y (map '' Metric.ball p δ⁻¹) ≤ δ

namespace ClosedBallApproximation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {p : X} {q : Y} {R ε : ℝ}

/-- Extend a closed-ball approximation map to the whole source by sending
points outside the tested ball to the target basepoint. -/
def wholeMap (C : ClosedBallApproximation p q R ε) : X → Y := fun x ↦
  by
    classical
    exact if hx : x ∈ Metric.closedBall p R then C.map ⟨x, hx⟩ else q

@[simp] theorem wholeMap_of_mem
    (C : ClosedBallApproximation p q R ε) {x : X}
    (hx : x ∈ Metric.closedBall p R) :
    C.wholeMap x = C.map ⟨x, hx⟩ := by
  simp only [wholeMap, dite_eq_left hx]

@[simp] theorem wholeMap_basepoint (C : ClosedBallApproximation p q R ε) :
    C.wholeMap p = q := by
  have hp : p ∈ Metric.closedBall p R :=
    Metric.mem_closedBall_self (C.error_pos.trans C.error_lt_radius).le
  rw [C.wholeMap_of_mem hp]
  rw [show (⟨p, hp⟩ : Metric.closedBall p R) =
      closedBallCenter p R ε C.error_pos C.error_lt_radius by
    apply Subtype.ext
    rfl]
  exact C.map_basepoint

/-- Convert sufficiently accurate all-radii data to the literal
Kleiner--Lott parameter convention. -/
def toKleinerLott
    {δ : ℝ} (A : ClosedBallApproximation p q (δ⁻¹ + δ) (δ / 4))
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    KleinerLottApproximation p q δ := by
  have hhalf : 2 * (δ / 4) < δ⁻¹ := by
    have hsmall : 2 * (δ / 4) < 1 := by linarith
    exact hsmall.trans ((one_lt_inv₀ hδ).2 hδ1)
  have hinv : δ⁻¹ ≤ δ⁻¹ + δ := by linarith
  let B := A.restrict δ⁻¹ hhalf hinv
  refine
    { parameter_pos := hδ
      parameter_lt_one := hδ1
      map := B.wholeMap
      map_basepoint := B.wholeMap_basepoint
      distortion := ?_
      dense := ?_ }
  · intro x hx x' hx'
    have hxc : x ∈ Metric.closedBall p δ⁻¹ :=
      Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx).le
    have hx'c : x' ∈ Metric.closedBall p δ⁻¹ :=
      Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx').le
    rw [B.wholeMap_of_mem hxc, B.wholeMap_of_mem hx'c]
    exact (B.distortion ⟨x, hxc⟩ ⟨x', hx'c⟩).le.trans (by linarith)
  · intro y hy
    have hyB : y ∈ Metric.closedBall q (δ⁻¹ - 2 * (δ / 4)) := by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_ball.mp hy).le.trans (by linarith)
    obtain ⟨x, hyx⟩ := B.covers y hyB
    have hrad := B.basepoint_distortion x
    rw [abs_lt] at hrad
    have hqy : dist q y < δ⁻¹ - δ := by
      simpa only [dist_comm] using Metric.mem_ball.mp hy
    have hqfx : dist q (B.map x) ≤ dist q y + dist y (B.map x) :=
      dist_triangle _ _ _
    have hxlt : dist (x : X) p < δ⁻¹ := by
      rw [dist_comm]
      linarith
    have hxball : (x : X) ∈ Metric.ball p δ⁻¹ := Metric.mem_ball.mpr hxlt
    calc
      Metric.infDist y (B.wholeMap '' Metric.ball p δ⁻¹) ≤
          dist y (B.wholeMap (x : X)) :=
        Metric.infDist_le_dist_of_mem ⟨(x : X), hxball, rfl⟩
      _ = dist y (B.map x) := by rw [B.wholeMap_of_mem x.2]
      _ ≤ δ := hyx.le.trans (by linarith)

end ClosedBallApproximation

namespace KleinerLottApproximation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {p : X} {q : Y} {δ : ℝ}

/-- Restrict a Kleiner--Lott map to a fixed closed ball.  The extra factor
three handles both non-strict inequalities and a potentially unattained
distance-to-image infimum. -/
def toClosed
    (K : KleinerLottApproximation p q δ)
    (R : ℝ) (h3δR : 3 * δ < R) (hRinv : R < δ⁻¹) :
    ClosedBallApproximation p q R (3 * δ) where
  error_pos := mul_pos (by norm_num) K.parameter_pos
  error_lt_radius := h3δR
  map x := K.map (x : X)
  map_basepoint := K.map_basepoint
  distortion x x' := by
    have hx : (x : X) ∈ Metric.ball p δ⁻¹ := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp x.2).trans_lt hRinv
    have hx' : (x' : X) ∈ Metric.ball p δ⁻¹ := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp x'.2).trans_lt hRinv
    exact (K.distortion (x : X) hx (x' : X) hx').trans_lt
      (by linarith [K.parameter_pos])
  covers y hy := by
    have hyKL : y ∈ Metric.ball q (δ⁻¹ - δ) := by
      rw [Metric.mem_ball]
      have hy' := Metric.mem_closedBall.mp hy
      exact hy'.trans_lt (by linarith [K.parameter_pos])
    have himage : (K.map '' Metric.ball p δ⁻¹).Nonempty := by
      refine ⟨K.map p, p, ?_, rfl⟩
      exact Metric.mem_ball_self (inv_pos.mpr K.parameter_pos)
    have hinf : Metric.infDist y (K.map '' Metric.ball p δ⁻¹) < 2 * δ :=
      (K.dense y hyKL).trans_lt (by linarith [K.parameter_pos])
    obtain ⟨_, ⟨x, hx, rfl⟩, hyx⟩ :=
      (Metric.infDist_lt_iff himage).mp hinf
    have hp : p ∈ Metric.ball p δ⁻¹ :=
      Metric.mem_ball_self (inv_pos.mpr K.parameter_pos)
    have hrad := K.distortion p hp x hx
    rw [K.map_basepoint, abs_le] at hrad
    have hqy : dist q y ≤ R - 3 * δ := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp hy
    have hqfx : dist q (K.map x) ≤ dist q y + dist y (K.map x) :=
      dist_triangle _ _ _
    have hxR : dist x p ≤ R := by
      rw [dist_comm]
      linarith
    refine ⟨⟨x, Metric.mem_closedBall.mpr hxR⟩, ?_⟩
    exact hyx.trans (by linarith [K.parameter_pos])

end KleinerLottApproximation

/-- The eventual Kleiner--Lott formulation: after a finite prefix there is
one positive parameter per index, tending to zero. -/
def EventuallyKleinerLottConverges
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (p : ∀ n, X n)
    (Y : Type*) [PseudoMetricSpace Y] [CompleteSpace Y] (q : Y) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Nonempty (KleinerLottApproximation (p n) q (δ n))

/-- At each reciprocal integer scale, pointed convergence eventually gives
literal Kleiner--Lott approximation data. -/
theorem eventually_kleinerLott_of_pointedGHConverges
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (p : ∀ n, X n)
    (Y : Type*) [PseudoMetricSpace Y] [CompleteSpace Y] (q : Y)
    (h : PointedGHConverges X p Y q) (k : ℕ) :
    ∀ᶠ n in atTop,
      Nonempty (KleinerLottApproximation (p n) q
        (1 / ((k + 2 : ℕ) : ℝ))) := by
  let δ : ℝ := 1 / ((k + 2 : ℕ) : ℝ)
  have hkcast : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < k + 2)
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    simpa only [div_eq_mul_inv, one_mul, inv_one] using
      one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hkcast
  have hR : 0 < δ⁻¹ + δ := add_pos (inv_pos.mpr hδ) hδ
  have he : 0 < δ / 4 := div_pos hδ (by norm_num)
  have heR : δ / 4 < δ⁻¹ + δ := by
    have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ
    nlinarith
  filter_upwards [h (δ⁻¹ + δ) hR (δ / 4) he heR] with n hn
  obtain ⟨A⟩ := hn
  simpa only [δ] using
    (show Nonempty (KleinerLottApproximation (p n) q δ) from
      ⟨A.toKleinerLott hδ hδ1⟩)

/-- MC11, parameter form: the source's all-radii convergence is equivalent
to a tail of whole-space Kleiner--Lott approximations whose positive
parameters tend to zero.  The finite prefix is intentionally unrestricted. -/
theorem pointedGHConverges_iff_eventually_kleinerLott
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (p : ∀ n, X n)
    (Y : Type*) [PseudoMetricSpace Y] [CompleteSpace Y] (q : Y) :
    PointedGHConverges X p Y q ↔
      EventuallyKleinerLottConverges X p Y q := by
  constructor
  · intro h
    have htail : ∀ k : ℕ, ∀ᶠ n in atTop,
        Nonempty (KleinerLottApproximation (p n) q
          (1 / ((k + 2 : ℕ) : ℝ))) :=
      fun k ↦ eventually_kleinerLott_of_pointedGHConverges X p Y q h k
    let N : ℕ → ℕ := fun k ↦ Classical.choose (eventually_atTop.1 (htail k))
    have hN : ∀ k n, N k ≤ n →
        Nonempty (KleinerLottApproximation (p n) q
          (1 / ((k + 2 : ℕ) : ℝ))) := by
      intro k n hkn
      exact Classical.choose_spec (eventually_atTop.1 (htail k)) n hkn
    let level : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun k ↦ N k ≤ n) n
    have hlevel : Tendsto level atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [Ici_mem_atTop (max k (N k))] with n hn
      apply Nat.le_findGreatest
      · exact (le_max_left k (N k)).trans hn
      · exact (le_max_right k (N k)).trans hn
    let δ : ℕ → ℝ := fun n ↦ 1 / ((level n + 2 : ℕ) : ℝ)
    refine ⟨δ, ?_, ?_⟩
    · have hlevel2 : Tendsto (fun n ↦ level n + 2) atTop atTop :=
        (tendsto_add_atTop_nat 2).comp hlevel
      change Tendsto
        ((fun m : ℕ ↦ 1 / (m : ℝ)) ∘ fun n ↦ level n + 2) atTop (𝓝 0)
      exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hlevel2
    · filter_upwards [Ici_mem_atTop (N 0)] with n hn
      have hspec : N (level n) ≤ n := by
        change N (Nat.findGreatest (fun k ↦ N k ≤ n) n) ≤ n
        exact Nat.findGreatest_spec (P := fun k ↦ N k ≤ n)
          (Nat.zero_le n) hn
      simpa only [δ] using hN (level n) n hspec
  · rintro ⟨δ, hδ, hKL⟩ R hR ε hε hεR
    let b : ℝ := min (R / 4) (min (ε / 4) (1 / (R + 1)))
    have hb : 0 < b := by
      dsimp only [b]
      exact lt_min (div_pos hR (by norm_num))
        (lt_min (div_pos hε (by norm_num)) (one_div_pos.mpr (by linarith)))
    have hsmall : ∀ᶠ n in atTop, δ n < b :=
      (tendsto_order.1 hδ).2 b hb
    filter_upwards [hKL, hsmall] with n hn hnsmall
    obtain ⟨K⟩ := hn
    have hnR : δ n < R / 4 := hnsmall.trans_le (min_le_left _ _)
    have hnε : δ n < ε / 4 :=
      hnsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hninv : δ n < 1 / (R + 1) :=
      hnsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3R : 3 * δ n < R := by linarith
    have h3ε : 3 * δ n < ε := by linarith
    have hRinv : R < (δ n)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ K.parameter_pos]
      have hmul : δ n * (R + 1) < 1 :=
        (lt_div_iff₀ (by linarith : 0 < R + 1)).mp hninv
      nlinarith [K.parameter_pos]
    let C := K.toClosed R h3R hRinv
    exact ⟨C.enlargeError h3ε hεR⟩

/-- A closed-ball approximation becomes a global approximation when its
source ball is all of `X` and its covered target ball is all of `Y`. -/
def ClosedBallApproximation.toGlobal
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε : ℝ}
    (C : ClosedBallApproximation p q R ε)
    (hX : ∀ x : X, x ∈ Metric.closedBall p R)
    (hY : ∀ y : Y, y ∈ Metric.closedBall q (R - ε)) :
    GlobalApproximation (X := X) (Y := Y) ε where
  map x := C.map ⟨x, hX x⟩
  distortion x x' := by
    simpa only [abs_sub_comm] using (C.distortion ⟨x, hX x⟩ ⟨x', hX x'⟩).le
  covers y := by
    obtain ⟨x, hx⟩ := C.covers y (hY y)
    exact ⟨(x : X), hx.le⟩

/-- MC11, compact consequence: pointed convergence plus one uniform source
diameter bound implies compact Gromov--Hausdorff convergence. -/
theorem compactGHConverges_of_pointed_of_uniform_diameter
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] (p : ∀ n, X n)
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [CompleteSpace Y] (q : Y)
    (hpointed : PointedGHConverges X p Y q)
    (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ n, Metric.diam (Set.univ : Set (X n)) ≤ D) :
    CompactGHConverges X Y := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [] with n
    apply ha.trans_le
    change 0 ≤ dist (GromovHausdorff.toGHSpace (X n))
      (GromovHausdorff.toGHSpace Y)
    exact dist_nonneg
  · intro b hb
    let η : ℝ := b / 2
    let R : ℝ := max D (Metric.diam (Set.univ : Set Y)) + η + 1
    have hη : 0 < η := by dsimp only [η]; linarith
    have hR : 0 < R := by
      dsimp only [R]
      have hmax : 0 ≤ max D (Metric.diam (Set.univ : Set Y)) :=
        hD.trans (le_max_left _ _)
      linarith
    have hηR : η < R := by
      dsimp only [R]
      have hmax : 0 ≤ max D (Metric.diam (Set.univ : Set Y)) :=
        hD.trans (le_max_left _ _)
      linarith
    filter_upwards [hpointed R hR η hη hηR] with n hn
    obtain ⟨C⟩ := hn
    have hX : ∀ x : X n, x ∈ Metric.closedBall (p n) R := by
      intro x
      rw [Metric.mem_closedBall]
      apply (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ x) (Set.mem_univ (p n))).trans
      exact (hdiam n).trans (le_max_left _ _ |>.trans (by
        dsimp only [R]
        linarith [hη]))
    have hY : ∀ y : Y, y ∈ Metric.closedBall q (R - η) := by
      intro y
      rw [Metric.mem_closedBall]
      apply (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ y) (Set.mem_univ q)).trans
      dsimp only [R]
      exact (le_max_right D (Metric.diam (Set.univ : Set Y))).trans
        (by linarith)
    let G := C.toGlobal hX hY
    have hGH := compactGHDist_le_three_halves_of_globalApproximation hη.le G
    exact hGH.trans_lt (by dsimp only [η]; nlinarith)

end

end Poincare.Geometrization.Chapter03
