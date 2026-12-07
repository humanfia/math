module

public import Poincare.Geometrization.Chapter03.PointedApproximation

@[expose] public section

/-!
# GC blueprint, Chapter 3: scaling and recentering

This file formalizes MC10.  A positive scale produces an actual rescaled
pseudometric type with distance `λ d`, and the second construction changes
the basepoint while retaining the original map and explicit covering
witnesses.
-/

open Set
open scoped Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- A strictly positive real scaling factor. -/
structure MetricScale where
  val : ℝ
  pos : 0 < val

instance : Coe MetricScale ℝ := ⟨MetricScale.val⟩

/-- A copy of `X` whose metric is multiplied by `κ`. -/
def RescaledMetric (κ : MetricScale) (X : Type*) := X

namespace RescaledMetric

def mk {κ : MetricScale} {X : Type*} (x : X) : RescaledMetric κ X := x

def unmk {κ : MetricScale} {X : Type*} (x : RescaledMetric κ X) : X := x

@[simp] theorem unmk_mk {κ : MetricScale} {X : Type*} (x : X) :
    unmk (mk (κ := κ) x) = x := rfl

@[simp] theorem mk_unmk {κ : MetricScale} {X : Type*} (x : RescaledMetric κ X) :
    mk (unmk x) = x := rfl

instance {_κ : MetricScale} {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (RescaledMetric _κ X) := inferInstanceAs (TopologicalSpace X)

/-- The pseudometric structure whose distance is exactly `κ d`. -/
instance {κ : MetricScale} {X : Type*} [mX : PseudoMetricSpace X] :
    PseudoMetricSpace (RescaledMetric κ X) :=
  PseudoMetricSpace.ofDistTopology
    (fun x y ↦ (κ : ℝ) * @dist X mX.toDist (unmk x) (unmk y))
    (fun x ↦ by rw [mX.dist_self, mul_zero])
    (fun x y ↦ by rw [mX.dist_comm])
    (fun x y z ↦ by
      calc
        (κ : ℝ) * dist (unmk x) (unmk z) ≤
            (κ : ℝ) * (dist (unmk x) (unmk y) + dist (unmk y) (unmk z)) :=
          mul_le_mul_of_nonneg_left
            (mX.dist_triangle (unmk x) (unmk y) (unmk z)) κ.pos.le
        _ = (κ : ℝ) * dist (unmk x) (unmk y) +
            (κ : ℝ) * dist (unmk y) (unmk z) := mul_add _ _ _)
    (fun s ↦ by
      change IsOpen (show Set X from s) ↔ _
      constructor
      · intro hs x hx
        obtain ⟨r, hr, hrs⟩ := (Metric.isOpen_iff (α := X)).1 hs (unmk x) hx
        refine ⟨(κ : ℝ) * r, mul_pos κ.pos hr, ?_⟩
        intro y hxy
        have hxy' : @dist X mX.toDist (unmk x) (unmk y) < r :=
          (mul_lt_mul_iff_right₀ κ.pos).mp hxy
        have hyBall : unmk y ∈ Metric.ball (unmk x) r := by
          rw [Metric.mem_ball, mX.dist_comm]
          exact hxy'
        exact hrs hyBall
      · intro hs
        apply (Metric.isOpen_iff (α := X)).2
        intro x hx
        obtain ⟨r, hr, hrs⟩ := hs (mk (κ := κ) x) hx
        refine ⟨r / (κ : ℝ), div_pos hr κ.pos, ?_⟩
        intro y hy
        apply hrs (mk (κ := κ) y)
        change (κ : ℝ) * @dist X mX.toDist x y < r
        have hxy : @dist X mX.toDist x y < r / (κ : ℝ) := by
          rw [mX.dist_comm]
          exact Metric.mem_ball.mp hy
        calc
          (κ : ℝ) * dist x y < (κ : ℝ) * (r / (κ : ℝ)) :=
            (mul_lt_mul_iff_right₀ κ.pos).2 hxy
          _ = r := by field_simp [κ.pos.ne'])

/-- A positive rescaling of a genuine metric is again a genuine metric. -/
instance {κ : MetricScale} {X : Type*} [mX : MetricSpace X] :
    MetricSpace (RescaledMetric κ X) where
  toPseudoMetricSpace :=
    @RescaledMetric.instPseudoMetricSpace κ X mX.toPseudoMetricSpace
  eq_of_dist_eq_zero {x y} hxy := by
    apply congrArg mk
    apply mX.eq_of_dist_eq_zero
    have hscaled : (κ : ℝ) * dist (unmk x) (unmk y) = 0 := hxy
    exact (mul_eq_zero.mp hscaled).resolve_left κ.pos.ne'

/-- Compactness is unchanged by positive metric rescaling. -/
instance {κ : MetricScale} {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    CompactSpace (RescaledMetric κ X) :=
  inferInstanceAs (CompactSpace X)

@[simp] theorem dist_mk
    {κ : MetricScale} {X : Type*} [PseudoMetricSpace X] (x y : X) :
    dist (mk (κ := κ) x) (mk (κ := κ) y) = (κ : ℝ) * dist x y := rfl

@[simp] theorem dist_unmk
    {κ : MetricScale} {X : Type*} [PseudoMetricSpace X]
    (x y : RescaledMetric κ X) :
    dist x y = (κ : ℝ) * dist (unmk x) (unmk y) := rfl

/-- Scale a point of an original closed ball into the corresponding
rescaled closed ball. -/
def scaleClosedBall
    {κ : MetricScale} {X : Type*} [PseudoMetricSpace X]
    (p : X) (R : ℝ) (x : Metric.closedBall p R) :
    Metric.closedBall (mk (κ := κ) p) ((κ : ℝ) * R) :=
  ⟨mk (κ := κ) (x : X), Metric.mem_closedBall.mpr (by
    change (κ : ℝ) * dist (x : X) p ≤ (κ : ℝ) * R
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp x.2) κ.pos.le)⟩

/-- Forget the scaling on a point of a rescaled closed ball. -/
def unscaleClosedBall
    {κ : MetricScale} {X : Type*} [PseudoMetricSpace X]
    (p : X) (R : ℝ)
    (x : Metric.closedBall (mk (κ := κ) p) ((κ : ℝ) * R)) :
    Metric.closedBall p R :=
  ⟨unmk (x : RescaledMetric κ X), Metric.mem_closedBall.mpr (by
    have hx := Metric.mem_closedBall.mp x.2
    change (κ : ℝ) * dist (unmk (x : RescaledMetric κ X)) p ≤
      (κ : ℝ) * R at hx
    exact (mul_le_mul_iff_right₀ κ.pos).mp hx)⟩

end RescaledMetric

namespace ClosedBallApproximation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {p : X} {q : Y} {R ε : ℝ}

/-- Scaling both metrics, the radius, and the error by the same positive
factor preserves closed-ball approximation data. -/
def rescale
    (C : ClosedBallApproximation p q R ε) (κ : MetricScale) :
    ClosedBallApproximation
      (RescaledMetric.mk (κ := κ) p) (RescaledMetric.mk (κ := κ) q)
      ((κ : ℝ) * R) ((κ : ℝ) * ε) where
  error_pos := mul_pos κ.pos C.error_pos
  error_lt_radius := mul_lt_mul_of_pos_left C.error_lt_radius κ.pos
  map x := RescaledMetric.mk (κ := κ)
    (C.map (RescaledMetric.unscaleClosedBall p R x))
  map_basepoint := by
    apply congrArg (RescaledMetric.mk (κ := κ))
    rw [show RescaledMetric.unscaleClosedBall p R
        (closedBallCenter (RescaledMetric.mk (κ := κ) p) ((κ : ℝ) * R)
          ((κ : ℝ) * ε) (mul_pos κ.pos C.error_pos)
          (mul_lt_mul_of_pos_left C.error_lt_radius κ.pos)) =
        closedBallCenter p R ε C.error_pos C.error_lt_radius by
      apply Subtype.ext
      rfl]
    exact C.map_basepoint
  distortion x x' := by
    let xu := RescaledMetric.unscaleClosedBall p R x
    let xu' := RescaledMetric.unscaleClosedBall p R x'
    have h := C.distortion xu xu'
    change |(κ : ℝ) * dist (C.map xu) (C.map xu') -
      (κ : ℝ) * dist (xu : X) (xu' : X)| < (κ : ℝ) * ε
    rw [← mul_sub, abs_mul, abs_of_pos κ.pos]
    exact mul_lt_mul_of_pos_left h κ.pos
  covers y hy := by
    have hyu : RescaledMetric.unmk (y : RescaledMetric κ Y) ∈
        Metric.closedBall q (R - ε) := by
      rw [Metric.mem_closedBall]
      have h := Metric.mem_closedBall.mp hy
      change (κ : ℝ) * dist (RescaledMetric.unmk (y : RescaledMetric κ Y)) q ≤
        (κ : ℝ) * R - (κ : ℝ) * ε at h
      apply (mul_le_mul_iff_right₀ κ.pos).mp
      convert h using 1
      all_goals ring
    obtain ⟨x, hx⟩ := C.covers (RescaledMetric.unmk (y : RescaledMetric κ Y)) hyu
    refine ⟨RescaledMetric.scaleClosedBall p R x, ?_⟩
    change (κ : ℝ) * dist (RescaledMetric.unmk (y : RescaledMetric κ Y))
      (C.map x) < (κ : ℝ) * ε
    exact mul_lt_mul_of_pos_left hx κ.pos

/-- Include a recentered source ball in the original source ball. -/
def recenterLift
    (_C : ClosedBallApproximation p q R ε)
    (a : X) (s : ℝ) (hDsR : dist p a + s ≤ R) :
    Metric.closedBall a s → Metric.closedBall p R := fun x ↦
  ⟨(x : X), Metric.mem_closedBall.mpr (by
    have hxa := Metric.mem_closedBall.mp x.2
    calc
      dist (x : X) p ≤ dist (x : X) a + dist a p := dist_triangle _ _ _
      _ ≤ s + dist p a := by rw [dist_comm a p]; gcongr
      _ = dist p a + s := by ring
      _ ≤ R := hDsR)⟩

/-- MC10 recentering: restricting to the `s`-ball about `a` gives a
`3ε`-approximation based at `a` and `f(a)`. -/
def recenter
    (C : ClosedBallApproximation p q R ε)
    (a : X) (s : ℝ) (h3εs : 3 * ε < s) (hDsR : dist p a + s ≤ R) :
    let aR : Metric.closedBall p R := ⟨a, Metric.mem_closedBall.mpr (by
      calc
        dist a p = dist p a := dist_comm _ _
        _ ≤ dist p a + s := le_add_of_nonneg_right (by linarith [C.error_pos])
        _ ≤ R := hDsR)⟩
    ClosedBallApproximation a (C.map aR) s (3 * ε) := by
  let aR : Metric.closedBall p R := ⟨a, Metric.mem_closedBall.mpr (by
    calc
      dist a p = dist p a := dist_comm _ _
      _ ≤ dist p a + s := le_add_of_nonneg_right (by linarith [C.error_pos])
      _ ≤ R := hDsR)⟩
  refine
    { error_pos := mul_pos (by norm_num) C.error_pos
      error_lt_radius := h3εs
      map := fun x ↦ C.map (recenterLift C a s hDsR x)
      map_basepoint := ?_
      distortion := ?_
      covers := ?_ }
  · exact rfl
  · intro x x'
    exact (C.distortion (recenterLift C a s hDsR x)
      (recenterLift C a s hDsR x')).trans (by linarith [C.error_pos])
  · intro y hy
    have hrad := C.basepoint_distortion aR
    rw [abs_lt] at hrad
    have hya : dist y (C.map aR) ≤ s - 3 * ε := Metric.mem_closedBall.mp hy
    have hyq : dist y q ≤ dist y (C.map aR) + dist (C.map aR) q :=
      dist_triangle _ _ _
    have hyOld : y ∈ Metric.closedBall q (R - ε) := by
      rw [Metric.mem_closedBall]
      rw [dist_comm (C.map aR) q] at hyq
      linarith
    obtain ⟨xR, hyx⟩ := C.covers y hyOld
    have hdist := C.distortion aR xR
    rw [abs_lt] at hdist
    have hfx : dist (C.map aR) (C.map xR) ≤
        dist (C.map aR) y + dist y (C.map xR) := dist_triangle _ _ _
    have hxlt : dist a (xR : X) < s := by
      rw [dist_comm y (C.map aR)] at hya
      linarith
    let xs : Metric.closedBall a s :=
      ⟨(xR : X), Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hxlt.le)⟩
    refine ⟨xs, ?_⟩
    simpa only [recenterLift, xs] using hyx.trans (by linarith [C.error_pos])

end ClosedBallApproximation

end

end Poincare.Geometrization.Chapter03
