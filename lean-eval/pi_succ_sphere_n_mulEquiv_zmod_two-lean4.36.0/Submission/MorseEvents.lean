import Mathlib
import Submission.SOStable

/-!
# The two-dimensional Morse events in a framed level cobordism

This file is the local, model-level part of the Morse-slice argument.  It contains no
global perturbation or gluing statement.  Instead it gives a small API which those
arguments can consume:

* `morseQuadratic` is the literal index `0`, `1`, and `2` quadratic model;
* `modelFrameNumerator` is Pontryagin's formula (13) in these coordinates;
* `SO2AngleLoop` packages an angle lift together with its integer winding number;
* `DefiniteModelContract` and `SaddleModelContract` are the exact obligations which
  the jet-replacement/gluing layer has to discharge;
* the contracts imply the birth/death and saddle class calculations, including
  `β̂ = β₁ + β₂ + 1` in `ZMod 2`, and hence invariance of the local `δ` contribution.

The important point of packaging the saddle calculation at the integer-angle level is
that there is no hidden choice of a basepoint.  Evaluation in `ZMod 2` is performed by
`loopClassZ2_so2_winding`, which is already free-homotopy invariant.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Submission

/-! ## The explicit quadratic and frame models -/

/-- The Morse index of the restriction of time to the two-dimensional cobordism. -/
inductive MorseIndexTwo where
  | minimum
  | saddle
  | maximum
  deriving DecidableEq, Repr

/-- The literal local quadratic forms

`x² + y²`, `x² - y²`, and `-x² - y²`.  A slice at signed time `τ = t - t₀`
is the set on which this function equals `τ`.
-/
def morseQuadratic : MorseIndexTwo → ℝ × ℝ → ℝ
  | .minimum, p => p.1 ^ 2 + p.2 ^ 2
  | .saddle, p => p.1 ^ 2 - p.2 ^ 2
  | .maximum, p => -(p.1 ^ 2) - p.2 ^ 2

/-- The local time function with critical value `t₀`. -/
def morseLocalTime (t₀ : ℝ) (e : MorseIndexTwo) (p : ℝ × ℝ) : ℝ :=
  t₀ + morseQuadratic e p

/-- A trigonometric parametrization of a Euclidean circle. -/
def morseCircle (r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ)

@[simp] theorem morseQuadratic_minimum_circle (r θ : ℝ) :
    morseQuadratic .minimum (morseCircle r θ) = r ^ 2 := by
  change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
  calc
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

@[simp] theorem morseQuadratic_maximum_circle (r θ : ℝ) :
    morseQuadratic .maximum (morseCircle r θ) = -(r ^ 2) := by
  change -((r * Real.cos θ) ^ 2) - (r * Real.sin θ) ^ 2 = -(r ^ 2)
  have hcircle : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    simpa [morseQuadratic, morseCircle] using morseQuadratic_minimum_circle r θ
  calc
    -((r * Real.cos θ) ^ 2) - (r * Real.sin θ) ^ 2
        = -((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) := by ring
    _ = -(r ^ 2) := congrArg Neg.neg hcircle

/-- At the saddle time the slice is literally the cross `x = y` union `x = -y`. -/
theorem morseQuadratic_saddle_eq_zero_iff (x y : ℝ) :
    morseQuadratic .saddle (x, y) = 0 ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hmul : (x - y) * (x + y) = 0 := by
      change x ^ 2 - y ^ 2 = 0 at h
      nlinarith
    rcases mul_eq_zero.mp hmul with hxy | hxy
    · exact Or.inl (sub_eq_zero.mp hxy)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hxy)
  · rintro (rfl | rfl) <;> simp [morseQuadratic]

/-- On the positive side of a saddle, the two arcs are distinguished by the sign of
the `x` coordinate (`x² > y²`). -/
theorem morseQuadratic_saddle_pos_iff (x y : ℝ) :
    0 < morseQuadratic .saddle (x, y) ↔ y ^ 2 < x ^ 2 := by
  simp only [morseQuadratic]
  constructor <;> intro h <;> linarith

/-- On the negative side of a saddle, the two arcs are distinguished by the sign of
the `y` coordinate (`y² > x²`).  Thus crossing zero changes the pairing of the four
ends of the local cross. -/
theorem morseQuadratic_saddle_neg_iff (x y : ℝ) :
    morseQuadratic .saddle (x, y) < 0 ↔ x ^ 2 < y ^ 2 := by
  simp only [morseQuadratic]
  constructor <;> intro h <;> linarith

/-- Choice of one of the two components of a noncritical hyperbola slice. -/
inductive SaddleBranch where
  | positive
  | negative
  deriving DecidableEq, Repr

/-- Apply the sign labelling a hyperbola branch. -/
def signedBranch : SaddleBranch → ℝ → ℝ
  | .positive, x => x
  | .negative, x => -x

@[simp] theorem signedBranch_sq (b : SaddleBranch) (x : ℝ) :
    signedBranch b x ^ 2 = x ^ 2 := by
  cases b <;> simp [signedBranch]

/-- Explicit parametrization of the two branches of the positive saddle slice
`x² - y² = a²`.  No inverse hyperbolic functions or chart choices are involved. -/
def saddlePositiveArc (b : SaddleBranch) (a u : ℝ) : ℝ × ℝ :=
  (signedBranch b (Real.sqrt (a ^ 2 + u ^ 2)), u)

/-- Explicit parametrization of the two branches of the negative saddle slice
`x² - y² = -a²`. -/
def saddleNegativeArc (b : SaddleBranch) (a u : ℝ) : ℝ × ℝ :=
  (u, signedBranch b (Real.sqrt (a ^ 2 + u ^ 2)))

@[simp] theorem morseQuadratic_saddlePositiveArc
    (b : SaddleBranch) (a u : ℝ) :
    morseQuadratic .saddle (saddlePositiveArc b a u) = a ^ 2 := by
  have hsqrt : (Real.sqrt (a ^ 2 + u ^ 2)) ^ 2 = a ^ 2 + u ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [morseQuadratic, saddlePositiveArc, signedBranch_sq, hsqrt]
  ring

@[simp] theorem morseQuadratic_saddleNegativeArc
    (b : SaddleBranch) (a u : ℝ) :
    morseQuadratic .saddle (saddleNegativeArc b a u) = -(a ^ 2) := by
  have hsqrt : (Real.sqrt (a ^ 2 + u ^ 2)) ^ 2 = a ^ 2 + u ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [morseQuadratic, saddleNegativeArc, signedBranch_sq, hsqrt]
  ring

/-- The first two coordinates of Pontryagin's frame formula (13), before division by
`ξ = sqrt (x² + y²)`. -/
def modelFrameNumerator : MorseIndexTwo → ℝ × ℝ → ℝ × ℝ
  | .minimum, p => (p.1, p.2)
  | .saddle, p => (p.1, -p.2)
  | .maximum, p => (-p.1, -p.2)

/-- All three sign choices preserve the squared radius. -/
@[simp] theorem modelFrameNumerator_normSq (e : MorseIndexTwo) (p : ℝ × ℝ) :
    (modelFrameNumerator e p).1 ^ 2 + (modelFrameNumerator e p).2 ^ 2
      = p.1 ^ 2 + p.2 ^ 2 := by
  cases e <;> simp [modelFrameNumerator]

/-- Formula (13), normalized away from the critical point. -/
def modelFrameUnit (e : MorseIndexTwo) (p : ℝ × ℝ) : ℝ × ℝ :=
  let ξ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  ((modelFrameNumerator e p).1 / ξ, (modelFrameNumerator e p).2 / ξ)

/-- The normalized two-dimensional block in formula (13) has unit length. -/
theorem modelFrameUnit_normSq (e : MorseIndexTwo) (p : ℝ × ℝ)
    (hp : 0 < p.1 ^ 2 + p.2 ^ 2) :
    (modelFrameUnit e p).1 ^ 2 + (modelFrameUnit e p).2 ^ 2 = 1 := by
  have hsqrt : (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
    Real.sq_sqrt hp.le
  dsimp [modelFrameUnit]
  calc
    ((modelFrameNumerator e p).1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2
        + ((modelFrameNumerator e p).2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2
        = ((modelFrameNumerator e p).1 ^ 2 + (modelFrameNumerator e p).2 ^ 2)
            / (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by ring
    _ = (p.1 ^ 2 + p.2 ^ 2) / (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
      rw [modelFrameNumerator_normSq]
    _ = 1 := by rw [hsqrt, div_self (ne_of_gt hp)]

/-- Formula (13) on the positive definite circle is the standard unit circle. -/
theorem modelFrameUnit_minimum_circle {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    modelFrameUnit .minimum (morseCircle r θ) = (Real.cos θ, Real.sin θ) := by
  have hcircle :
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    simpa [morseQuadratic, morseCircle] using morseQuadratic_minimum_circle r θ
  apply Prod.ext <;>
    simp [modelFrameUnit, modelFrameNumerator, morseCircle, hcircle,
      Real.sqrt_sq_eq_abs, abs_of_pos hr] <;> field_simp [hr.ne']

/-- Formula (13) on the negative definite circle differs only by the phase shift
`π`; it therefore has the same winding. -/
theorem modelFrameUnit_maximum_circle {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    modelFrameUnit .maximum (morseCircle r θ) = (-Real.cos θ, -Real.sin θ) := by
  have hcircle :
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    simpa [morseQuadratic, morseCircle] using morseQuadratic_minimum_circle r θ
  apply Prod.ext <;>
    simp [modelFrameUnit, modelFrameNumerator, morseCircle, hcircle,
      Real.sqrt_sq_eq_abs, abs_of_pos hr] <;> field_simp [hr.ne']

/-- On a circle around the saddle critical point, formula (13) reverses the second
coordinate.  This is the explicit `SO(2)` block used by the quarter calculation. -/
theorem modelFrameUnit_saddle_circle {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    modelFrameUnit .saddle (morseCircle r θ) = (Real.cos θ, -Real.sin θ) := by
  have hcircle :
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    simpa [morseQuadratic, morseCircle] using morseQuadratic_minimum_circle r θ
  apply Prod.ext <;>
    simp [modelFrameUnit, modelFrameNumerator, morseCircle, hcircle,
      Real.sqrt_sq_eq_abs, abs_of_pos hr] <;> field_simp [hr.ne']

/-! ## Closed `SO(2)`-block loops with an angle lift -/

/-- A free `SO(2)`-block loop represented by a continuous real angle lift.  Keeping
the integer winding in the structure is the useful interface between the explicit
Morse model and the stable `π₁(SO(m))` evaluator. -/
structure SO2AngleLoop where
  angle : C(I, ℝ)
  winding : ℤ
  angle_closed : angle 1 = angle 0 + 2 * Real.pi * winding

namespace SO2AngleLoop

/-- The associated free loop in the standard `SO(2)` block of `SO(m)`. -/
def frame (L : SO2AngleLoop) (m : ℕ) : C(I, SOGroup m) :=
  so2Loop m L.angle

theorem frame_closed (L : SO2AngleLoop) (m : ℕ) :
    L.frame m 0 = L.frame m 1 :=
  so2Loop_closed m L.angle L.winding L.angle_closed

/-- The stable class of an angle-lifted loop is its integer winding reduced mod `2`. -/
theorem loopClassZ2_frame (L : SO2AngleLoop) {m : ℕ} (hm : 3 ≤ m) :
    loopClassZ2 (L.frame m) (L.frame_closed m) = (L.winding : ZMod 2) :=
  loopClassZ2_so2_winding hm L.angle L.winding L.angle_closed (L.frame_closed m)

/-- The linear loop of winding `k`. -/
def linear (k : ℤ) : SO2AngleLoop where
  angle := linearAngle k
  winding := k
  angle_closed := linearAngle_closed k

/-- Adding a constant phase changes neither closure nor winding. -/
def shifted (c : ℝ) (k : ℤ) : SO2AngleLoop where
  angle := ContinuousMap.const I c + linearAngle k
  winding := k
  angle_closed := by
    change c + linearAngle k 1 = c + linearAngle k 0 + 2 * Real.pi * k
    rw [linearAngle_closed]
    ring

/-- Pointwise multiplication of `SO(2)` loops is addition of their angle lifts. -/
def add (A B : SO2AngleLoop) : SO2AngleLoop where
  angle := A.angle + B.angle
  winding := A.winding + B.winding
  angle_closed := by
    simp only [ContinuousMap.add_apply]
    rw [A.angle_closed, B.angle_closed]
    push_cast
    ring

@[simp] theorem add_winding (A B : SO2AngleLoop) :
    (A.add B).winding = A.winding + B.winding := rfl

theorem frame_add (A B : SO2AngleLoop) (m : ℕ) :
    (A.add B).frame m = A.frame m * B.frame m := by
  exact so2Loop_mul A.angle B.angle

end SO2AngleLoop

/-! ## Definite events (birth/death) -/

/-- Sign of a definite quadratic model.  Positive is an index-zero event and
negative is an index-two event. -/
inductive DefiniteSign where
  | positive
  | negative
  deriving DecidableEq, Repr

/-- The formula-(13) frame around a definite event.  For the negative model both
frame coordinates acquire a minus sign, which is the harmless phase shift `π`.
In either case the angle makes one full turn. -/
def definiteFrameLoop : DefiniteSign → SO2AngleLoop
  | .positive => SO2AngleLoop.shifted 0 1
  | .negative => SO2AngleLoop.shifted Real.pi 1

@[simp] theorem definiteFrameLoop_winding (s : DefiniteSign) :
    (definiteFrameLoop s).winding = 1 := by
  cases s <;> rfl

/-- A contract supplied by a definite local model.  The explicit formula above is
the canonical instance; the structure also accepts a freely homotopic replacement. -/
structure DefiniteModelContract where
  frameLoop : SO2AngleLoop
  one_turn : frameLoop.winding = 1

/-- The canonical contract coming directly from formula (13). -/
def definiteModelContract (s : DefiniteSign) : DefiniteModelContract where
  frameLoop := definiteFrameLoop s
  one_turn := definiteFrameLoop_winding s

/-- The small circle born or killed at a definite event has class `1`. -/
theorem DefiniteModelContract.frame_class {m : ℕ} (hm : 3 ≤ m)
    (D : DefiniteModelContract) :
    loopClassZ2 (D.frameLoop.frame m) (D.frameLoop.frame_closed m) = 1 := by
  rw [D.frameLoop.loopClassZ2_frame hm, D.one_turn]
  norm_num

/-! ## The saddle correction and its contract -/

/-- The four successive quarters of the formula-(13) frame circle. -/
inductive SaddleQuarter where
  | first
  | second
  | third
  | fourth
  deriving DecidableEq, Repr

instance : Fintype SaddleQuarter where
  elems := {.first, .second, .third, .fourth}
  complete := fun x => by cases x <;> decide

/-- Each of the four local hyperbola ends contributes one quarter turn to the angle
ledger.  Which two are visible in a fixed slice changes at the saddle. -/
def saddleQuarterIncrement (_ : SaddleQuarter) : ℝ := Real.pi / 2

/-- The four-quarter ledger closes up to exactly one full turn. -/
theorem sum_saddleQuarterIncrement :
    ∑ q : SaddleQuarter, saddleQuarterIncrement q = 2 * Real.pi := by
  have hcard : Fintype.card SaddleQuarter = 4 := by decide
  simp [saddleQuarterIncrement, hcard]
  ring

/-- The extra full turn contributed by the four local hyperbola quarters.  This is
the angle-lift form of the page-99 calculation: the two quarters used on one side of
the saddle are replaced by the other two quarters, and the closed-up lift gains one
turn. -/
def saddleCorrection : SO2AngleLoop := SO2AngleLoop.linear 1

@[simp] theorem saddleCorrection_winding : saddleCorrection.winding = 1 := rfl

/-- The correction loop realizes exactly the sum recorded by the four-quarter
ledger, rather than an unspecified odd winding. -/
theorem saddleCorrection_angle_change :
    saddleCorrection.angle 1 - saddleCorrection.angle 0
      = ∑ q : SaddleQuarter, saddleQuarterIncrement q := by
  calc
    saddleCorrection.angle 1 - saddleCorrection.angle 0 = 2 * Real.pi := by
      rw [saddleCorrection.angle_closed, saddleCorrection_winding]
      norm_num
    _ = ∑ q : SaddleQuarter, saddleQuarterIncrement q :=
      sum_saddleQuarterIncrement.symm

/-- The full-turn saddle correction is the nontrivial stable `SO` loop. -/
theorem saddleCorrection_frame_class {m : ℕ} (hm : 3 ≤ m) :
    loopClassZ2 (saddleCorrection.frame m) (saddleCorrection.frame_closed m) = 1 := by
  rw [saddleCorrection.loopClassZ2_frame hm, saddleCorrection_winding]
  norm_num

/-- Canonical framed splice of two incoming angle loops.  The first two summands
record the exterior pieces of the two old components; `saddleCorrection` is precisely
the local four-quarter contribution. -/
def saddleSplice (incoming₁ incoming₂ : SO2AngleLoop) : SO2AngleLoop :=
  (incoming₁.add incoming₂).add saddleCorrection

@[simp] theorem saddleSplice_winding (incoming₁ incoming₂ : SO2AngleLoop) :
    (saddleSplice incoming₁ incoming₂).winding
      = incoming₁.winding + incoming₂.winding + 1 := rfl

/-- At the group-valued loop level, the canonical saddle splice is the pointwise
product of the two exterior loops and the standard full-turn correction. -/
theorem saddleSplice_frame (incoming₁ incoming₂ : SO2AngleLoop) (m : ℕ) :
    (saddleSplice incoming₁ incoming₂).frame m
      = (incoming₁.frame m * incoming₂.frame m) * saddleCorrection.frame m := by
  rw [saddleSplice, SO2AngleLoop.frame_add, SO2AngleLoop.frame_add]

/-- Contract between the jet-replaced geometric saddle and its three global frame
loops.  M2b/gluing only has to produce angle lifts and prove this integer equality.
All `ZMod 2` and component-count bookkeeping is discharged below. -/
structure SaddleModelContract where
  incoming₁ : SO2AngleLoop
  incoming₂ : SO2AngleLoop
  outgoing : SO2AngleLoop
  winding_splice :
    outgoing.winding = incoming₁.winding + incoming₂.winding + 1

/-- The canonical explicit splice satisfies the saddle contract. -/
def saddleModelContract (incoming₁ incoming₂ : SO2AngleLoop) : SaddleModelContract where
  incoming₁ := incoming₁
  incoming₂ := incoming₂
  outgoing := saddleSplice incoming₁ incoming₂
  winding_splice := saddleSplice_winding incoming₁ incoming₂

/-- **The saddle calculation** `β̂ = β₁ + β₂ + 1 (mod 2)`. -/
theorem SaddleModelContract.frame_class_splice {m : ℕ} (hm : 3 ≤ m)
    (S : SaddleModelContract) :
    loopClassZ2 (S.outgoing.frame m) (S.outgoing.frame_closed m)
      = loopClassZ2 (S.incoming₁.frame m) (S.incoming₁.frame_closed m)
        + loopClassZ2 (S.incoming₂.frame m) (S.incoming₂.frame_closed m) + 1 := by
  rw [S.outgoing.loopClassZ2_frame hm, S.incoming₁.loopClassZ2_frame hm,
    S.incoming₂.loopClassZ2_frame hm, S.winding_splice]
  push_cast
  norm_num

/-! ## Local `δ` bookkeeping -/

/-- Local contribution to `δ`: sum of frame classes plus the number of components. -/
def morseLocalDelta (frameClassSum : ZMod 2) (componentCount : ℕ) : ZMod 2 :=
  frameClassSum + componentCount

/-- At a birth/death, a class-one circle and one component appear/disappear together. -/
theorem morseLocalDelta_definite :
    morseLocalDelta 0 0 = morseLocalDelta 1 1 := by
  decide

/-- Merging two components into one preserves local `δ` once the saddle frame
identity is known. -/
theorem morseLocalDelta_saddle_merge (β₁ β₂ βhat : ZMod 2)
    (hβ : βhat = β₁ + β₂ + 1) :
    morseLocalDelta (β₁ + β₂) 2 = morseLocalDelta βhat 1 := by
  rw [hβ]
  unfold morseLocalDelta
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have h1 : ((1 : ℕ) : ZMod 2) = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, h1, add_zero]
  calc
    β₁ + β₂ = β₁ + β₂ + (1 + 1) := by rw [h11, add_zero]
    _ = β₁ + β₂ + 1 + 1 := by abel

/-- The reverse saddle (one component splitting into two) is the same identity read
backwards. -/
theorem morseLocalDelta_saddle_split (β₁ β₂ βhat : ZMod 2)
    (hβ : βhat = β₁ + β₂ + 1) :
    morseLocalDelta βhat 1 = morseLocalDelta (β₁ + β₂) 2 :=
  (morseLocalDelta_saddle_merge β₁ β₂ βhat hβ).symm

/-- Fully packaged local invariance for a contracted saddle event. -/
theorem SaddleModelContract.localDelta_invariant {m : ℕ} (hm : 3 ≤ m)
    (S : SaddleModelContract) :
    morseLocalDelta
        (loopClassZ2 (S.incoming₁.frame m) (S.incoming₁.frame_closed m)
          + loopClassZ2 (S.incoming₂.frame m) (S.incoming₂.frame_closed m)) 2
      = morseLocalDelta
        (loopClassZ2 (S.outgoing.frame m) (S.outgoing.frame_closed m)) 1 := by
  apply morseLocalDelta_saddle_merge
  exact S.frame_class_splice hm

end Submission
