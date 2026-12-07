import Mathlib
import Submission.MorseLedgerCobordism

/-!
# Recursive assembly of spatially flat signed configurations

The local birth, death, and saddle models used by the normalization argument
all have a common nonzero value away from a compact ball.  This file packages
exactly the bookkeeping needed to put finitely many such models into pairwise
separated positions.

The construction is concrete: the first configuration stays fixed, and every
new configuration is translated along the zeroth coordinate axis until the
distance between the old enclosing ball and the new ball is exactly `1`.
Juxtaposition then gives one new enclosing ball, so the operation iterates by
`List.foldl`.
-/

noncomputable section

open Set Function Metric
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

variable {n : ℕ}

/-! ## Flat signed configurations -/

/-- A signed framed presentation together with an explicit ball outside which
its defining map is the fixed background value `c`.

Keeping the center and radius as data, rather than merely asking for their
existence, makes spatial separation compositional. -/
structure FlatSignedConfiguration
    (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) where
  X : FramedLevelSet n
  sign : FiberSign X
  center : EuclideanSpace ℝ (Fin (n + 1))
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  flatOutside : X.FlatOutside c center radius

namespace FlatSignedConfiguration

variable {c : EuclideanSpace ℝ (Fin n)}

/-- Translation preserves the background value and the certified radius. -/
def translate (A : FlatSignedConfiguration n c)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    FlatSignedConfiguration n c where
  X := A.X.translate w
  sign := A.sign.translate w
  center := A.center + w
  radius := A.radius
  radius_nonneg := A.radius_nonneg
  flatOutside := A.flatOutside.translate w

@[simp] theorem translate_center (A : FlatSignedConfiguration n c)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (A.translate w).center = A.center + w :=
  rfl

@[simp] theorem translate_radius (A : FlatSignedConfiguration n c)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (A.translate w).radius = A.radius :=
  rfl

/-- Translate a configuration so that its certified center is exactly `p`. -/
def recenter (A : FlatSignedConfiguration n c)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    FlatSignedConfiguration n c :=
  A.translate (p - A.center)

@[simp] theorem recenter_center (A : FlatSignedConfiguration n c)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (A.recenter p).center = p := by
  simp [recenter, sub_eq_add_neg, add_left_comm]

@[simp] theorem recenter_radius (A : FlatSignedConfiguration n c)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (A.recenter p).radius = A.radius :=
  rfl

/-- Juxtaposition of two already separated configurations.  The resulting
certificate uses the first center and the enclosing radius supplied by
`FramedLevelSet.flatOutside_juxtapose`. -/
def juxtapose (hc : c ≠ 0) (A B : FlatSignedConfiguration n c)
    (hsep : A.radius + B.radius < dist A.center B.center) :
    FlatSignedConfiguration n c where
  X := A.X.juxtapose B.X hc A.flatOutside B.flatOutside hsep
  sign := A.sign.juxtapose B.sign hc A.flatOutside B.flatOutside hsep
  center := A.center
  radius := dist A.center B.center + B.radius
  radius_nonneg := add_nonneg dist_nonneg B.radius_nonneg
  flatOutside := FramedLevelSet.flatOutside_juxtapose A.X B.X hc
    A.flatOutside B.flatOutside hsep B.radius_nonneg

@[simp] theorem juxtapose_center (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c)
    (hsep : A.radius + B.radius < dist A.center B.center) :
    (juxtapose hc A B hsep).center = A.center :=
  rfl

@[simp] theorem juxtapose_radius (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c)
    (hsep : A.radius + B.radius < dist A.center B.center) :
    (juxtapose hc A B hsep).radius = dist A.center B.center + B.radius :=
  rfl

/-! ## Canonical axial placement -/

/-- A displacement of signed length `r` along the zeroth coordinate axis. -/
def axisShift (n : ℕ) (r : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (0 : Fin (n + 1)) r

@[simp] theorem norm_axisShift (n : ℕ) (r : ℝ) :
    ‖axisShift n r‖ = |r| := by
  simp [axisShift, PiLp.norm_single, Real.norm_eq_abs]

/-- The point at signed axial displacement `r` from `p`. -/
def axisPoint (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  p + axisShift n r

/-- Put `B` one unit beyond the sum of the certified radii of `A` and `B`. -/
def placeAfter (A B : FlatSignedConfiguration n c) :
    FlatSignedConfiguration n c :=
  B.recenter (axisPoint A.center (A.radius + B.radius + 1))

@[simp] theorem placeAfter_center (A B : FlatSignedConfiguration n c) :
    (placeAfter A B).center =
      axisPoint A.center (A.radius + B.radius + 1) := by
  simp [placeAfter]

@[simp] theorem placeAfter_radius (A B : FlatSignedConfiguration n c) :
    (placeAfter A B).radius = B.radius :=
  rfl

/-- The exact center distance used by the automatic placement. -/
theorem dist_center_placeAfter (A B : FlatSignedConfiguration n c) :
    dist A.center (placeAfter A B).center = A.radius + B.radius + 1 := by
  have hnonneg : 0 ≤ A.radius + B.radius + 1 := by
    linarith [A.radius_nonneg, B.radius_nonneg]
  simp [placeAfter, axisPoint, dist_eq_norm, norm_axisShift,
    abs_of_nonneg hnonneg]

/-- Automatic axial placement leaves an open gap of exactly one unit. -/
theorem separated_placeAfter (A B : FlatSignedConfiguration n c) :
    A.radius + (placeAfter A B).radius <
      dist A.center (placeAfter A B).center := by
  rw [dist_center_placeAfter, placeAfter_radius]
  linarith

/-- Adjoin one configuration on the standard axis, with separation proved
internally. -/
def cons (hc : c ≠ 0) (A B : FlatSignedConfiguration n c) :
    FlatSignedConfiguration n c :=
  juxtapose hc A (placeAfter A B) (separated_placeAfter A B)

@[simp] theorem cons_center (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c) :
    (cons hc A B).center = A.center :=
  rfl

theorem cons_flatOutside (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c) :
    (cons hc A B).X.FlatOutside c (cons hc A B).center
      (cons hc A B).radius :=
  (cons hc A B).flatOutside

/-! ## Empty and finite assemblies -/

/-- The empty presentation with the prescribed nonzero background. -/
def backgroundFLS (c : EuclideanSpace ℝ (Fin n)) (hc : c ≠ 0) :
    FramedLevelSet n where
  g := fun _ => c
  smooth := contDiff_const
  fiber_bounded := by
    simp [hc]
  regular := by
    intro v hv
    exact (hc hv).elim

/-- A harmless constant-positive label on the empty presentation. -/
def backgroundSign (c : EuclideanSpace ℝ (Fin n)) (hc : c ≠ 0) :
    FiberSign (backgroundFLS c hc) where
  toFun := fun _ => 1
  continuous := continuous_const
  nonzero := by simp

/-- Identity object for an empty list of components.  Its certified ball has
radius zero; the map is in fact equal to `c` everywhere. -/
def empty (c : EuclideanSpace ℝ (Fin n)) (hc : c ≠ 0) :
    FlatSignedConfiguration n c where
  X := backgroundFLS c hc
  sign := backgroundSign c hc
  center := 0
  radius := 0
  radius_nonneg := le_rfl
  flatOutside := by
    intro v hv
    rfl

/-- Starting from one configuration, place each subsequent configuration on
the standard axis.  This is the concrete `List.foldl` implementation. -/
def assembleFrom (hc : c ≠ 0) (A : FlatSignedConfiguration n c)
    (tail : List (FlatSignedConfiguration n c)) :
    FlatSignedConfiguration n c :=
  tail.foldl (cons hc) A

@[simp] theorem assembleFrom_nil (hc : c ≠ 0)
    (A : FlatSignedConfiguration n c) :
    assembleFrom hc A [] = A :=
  rfl

@[simp] theorem assembleFrom_cons (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c)
    (tail : List (FlatSignedConfiguration n c)) :
    assembleFrom hc A (B :: tail) =
      assembleFrom hc (cons hc A B) tail :=
  rfl

/-- Assemble an arbitrary finite list.  The empty list is represented by the
constant-background empty presentation; a nonempty list is assembled from its
head without inserting that empty presentation. -/
def assemble (c : EuclideanSpace ℝ (Fin n)) (hc : c ≠ 0) :
    List (FlatSignedConfiguration n c) → FlatSignedConfiguration n c
  | [] => empty c hc
  | A :: tail => assembleFrom hc A tail

@[simp] theorem assemble_nil (c : EuclideanSpace ℝ (Fin n)) (hc : c ≠ 0) :
    assemble c hc [] = empty c hc :=
  rfl

@[simp] theorem assemble_cons (hc : c ≠ 0)
    (A : FlatSignedConfiguration n c)
    (tail : List (FlatSignedConfiguration n c)) :
    assemble c hc (A :: tail) = assembleFrom hc A tail :=
  rfl

/-- The output of every nonempty fold carries the required global flatness
certificate. -/
theorem assembleFrom_flatOutside (hc : c ≠ 0)
    (A : FlatSignedConfiguration n c)
    (tail : List (FlatSignedConfiguration n c)) :
    (assembleFrom hc A tail).X.FlatOutside c
      (assembleFrom hc A tail).center (assembleFrom hc A tail).radius :=
  (assembleFrom hc A tail).flatOutside

/-- The output of the arbitrary-list assembly carries the required global
flatness certificate, including for the empty list. -/
theorem assemble_flatOutside (c : EuclideanSpace ℝ (Fin n)) (hc : c ≠ 0)
    (pieces : List (FlatSignedConfiguration n c)) :
    (assemble c hc pieces).X.FlatOutside c (assemble c hc pieces).center
      (assemble c hc pieces).radius :=
  (assemble c hc pieces).flatOutside

/-! ## Adjoining an unchanged assembled tail to a head move -/

/-- Place a certified tail after an arbitrary ball `(p,R)`.  This is the same
placement used by `cons`, but does not require the head endpoint presentation
to have been packaged as a `FlatSignedConfiguration`. -/
def placeAfterBound (p : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (tail : FlatSignedConfiguration n c) : FlatSignedConfiguration n c :=
  tail.recenter (axisPoint p (R + tail.radius + 1))

@[simp] theorem placeAfterBound_center
    (p : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (tail : FlatSignedConfiguration n c) :
    (placeAfterBound p R tail).center = axisPoint p (R + tail.radius + 1) := by
  simp [placeAfterBound]

@[simp] theorem placeAfterBound_radius
    (p : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (tail : FlatSignedConfiguration n c) :
    (placeAfterBound p R tail).radius = tail.radius :=
  rfl

theorem dist_placeAfterBound
    (p : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) (hR : 0 ≤ R)
    (tail : FlatSignedConfiguration n c) :
    dist p (placeAfterBound p R tail).center = R + tail.radius + 1 := by
  have hnonneg : 0 ≤ R + tail.radius + 1 := by
    linarith [tail.radius_nonneg]
  simp [placeAfterBound, axisPoint, dist_eq_norm, norm_axisShift,
    abs_of_nonneg hnonneg]

theorem separated_placeAfterBound
    (p : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) (hR : 0 ≤ R)
    (tail : FlatSignedConfiguration n c) :
    R + (placeAfterBound p R tail).radius <
      dist p (placeAfterBound p R tail).center := by
  rw [dist_placeAfterBound p R hR tail, placeAfterBound_radius]
  linarith

/-- A spatially flat signed head move extends over any unchanged certified
tail.  The tail is first translated to the canonical separated position and
then carried by the signed cylinder. -/
theorem nonempty_headMove_juxtapose_tail
    {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    (C : SignedFramedLevelCobordism S₀ S₁) (hc : c ≠ 0)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) (hR : 0 ≤ R)
    (hC : C.SpatialFlatOutside c p R)
    (tail : FlatSignedConfiguration n c) :
    let T := placeAfterBound p R tail
    let hsep : R + T.radius < dist p T.center :=
      separated_placeAfterBound p R hR tail
    Nonempty (SignedFramedLevelCobordism
      (S₀.juxtapose T.sign hc hC.flatOutside_source T.flatOutside hsep)
      (S₁.juxtapose T.sign hc hC.flatOutside_target T.flatOutside hsep)) := by
  dsimp only
  exact SignedFramedLevelCobordism.nonempty_juxtapose_tail C hc hC
    (placeAfterBound p R tail).sign (placeAfterBound p R tail).flatOutside
    (separated_placeAfterBound p R hR tail) hC.flatOutside_source
    hC.flatOutside_target

/-- Specialization of `nonempty_headMove_juxtapose_tail` to the recursively
assembled tail of an arbitrary finite list. -/
theorem nonempty_headMove_juxtapose_assembledTail
    {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    (C : SignedFramedLevelCobordism S₀ S₁) (hc : c ≠ 0)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) (hR : 0 ≤ R)
    (hC : C.SpatialFlatOutside c p R)
    (pieces : List (FlatSignedConfiguration n c)) :
    let tail := assemble c hc pieces
    let T := placeAfterBound p R tail
    let hsep : R + T.radius < dist p T.center :=
      separated_placeAfterBound p R hR tail
    Nonempty (SignedFramedLevelCobordism
      (S₀.juxtapose T.sign hc hC.flatOutside_source T.flatOutside hsep)
      (S₁.juxtapose T.sign hc hC.flatOutside_target T.flatOutside hsep)) := by
  dsimp only
  exact nonempty_headMove_juxtapose_tail C hc p R hR hC
    (assemble c hc pieces)

end FlatSignedConfiguration

end Submission
