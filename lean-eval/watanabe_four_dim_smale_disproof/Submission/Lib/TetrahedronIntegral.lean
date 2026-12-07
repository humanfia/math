import Submission.Lib.FramedDisk
import Submission.Lib.DiskGraphForms
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The tetrahedron integral in a clutching chart

Use a square with coordinates `(s,t)` for the first disk of a clutching
sphere. Along `s = 1` the change to the second chart is the motion at
time `t`. The second chart carries the standard angular propagator.

The interior integral uses ordinary Euclidean coordinates. Each admissible
two-point form is supplied in polar coordinates including the finite
collision face. The collision, seam, and exterior prescriptions refer to
pullbacks on the total space, including the parameter directions.
-/

namespace Submission.Lib.TetrahedronIntegral

open NormedSpace MeasureTheory
open scoped ContDiff

noncomputable section

abbrev E := FixedDisk.V 4
abbrev Base := ℝ × ℝ
abbrev PairChart := Base × (E × E)
abbrev PolarChart := Base × E × ℝ × E
abbrev ThreeForm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X → X [⋀^Fin 3]→L[ℝ] ℝ

def square : Set Base := Set.Icc 0 1 ×ˢ Set.Icc 0 1

abbrev LoopGroup := FundamentalGroup (FramedDisk.Space 4) (FramedDisk.basepoint 4)

/-- Smooth coordinate extensions of the data of a based framed loop. The
uniform collar also fixes the extension of the frame outside the disk. -/
structure SmoothLoop where
  path : Path (FramedDisk.basepoint 4) (FramedDisk.basepoint 4)
  motion : ℝ × E → E
  frame : Base × E → E →L[ℝ] E
  smooth_motion : ContDiff ℝ ∞ motion
  smooth_frame : ContDiff ℝ ∞ frame
  motion_eq : ∀ (t : unitInterval) (x : E),
    motion (t, x) = FixedDisk.eval (path t).val.1.val x
  frame_eq : ∀ (s t : unitInterval) (x : ↥(FixedDisk.ball 4)),
    frame ((s, t), x) = ((path t).val.2 (s, x)).val
  collar : ∃ r < (1 : ℝ), ∀ q ∈ square, ∀ x : E, r < ‖x‖ →
    motion (q.2, x) = x ∧ frame (q, x) = ContinuousLinearMap.id ℝ E

def SmoothLoop.loopClass (p : SmoothLoop) : LoopGroup :=
  FundamentalGroup.fromPath ⟦p.path⟧

def pull {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (η : ThreeForm Y) : ThreeForm X :=
  fun x ↦ (η (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- Pull the polar form back to a pair of distinct points. -/
def interior (η : ThreeForm PolarChart) : ThreeForm PairChart :=
  pull (fun z : PairChart ↦
    let d := z.2.2 - z.2.1
    (z.1, z.2.1, ‖d‖, normalize d)) η

/-- Tangential trace of the form on a parameter side. The two points on
that side are expressed in the coordinates of the second disk. -/
def SideTrace (η : ThreeForm PolarChart) (side : ℝ → Base) (g : ℝ × E → E) : Prop :=
  ∀ z : ℝ × (E × E), z.1 ∈ Set.Icc 0 1 → z.2.1 ≠ z.2.2 →
    pull (fun w : ℝ × (E × E) ↦ (side w.1, w.2)) (interior η) z =
      pull (fun w : ℝ × (E × E) ↦ g (w.1, w.2.2) - g (w.1, w.2.1))
        DiskAngular.normalizedAngular z

/-- The exterior interpolation of the two chart coordinates. Its difference
is nonzero on a pair of distinct points if either point is far enough out. -/
def exteriorDifference (p : SmoothLoop) (z : PairChart) : E :=
  let chart (x : E) := x + z.1.1 • (p.motion (z.1.2, x) - x)
  chart z.2.2 - chart z.2.1

/-- A normalized closed two-point propagator for a clutched sphere. The
polar direction is a unit vector. Testing the trace after normalization
of an arbitrary nonzero vector records exactly its tangential pullback. -/
structure Propagator (p : SmoothLoop) where
  form : ThreeForm PolarChart
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 →
    ContDiffAt ℝ ∞ form z
  closed : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → extDeriv (interior form) z = 0
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1, w.2.swap)) (interior form) z = interior form z
  collision : ∀ z : PairChart, z.1 ∈ square → z.2.2 ≠ 0 →
    pull (fun w : PairChart ↦ (w.1, w.2.1, 0, normalize w.2.2)) form z =
      pull (fun w : PairChart ↦ p.frame (w.1, w.2.1) w.2.2) DiskAngular.normalizedAngular z
  exterior : ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior form z = pull (exteriorDifference p) DiskAngular.normalizedAngular z
  bottom : SideTrace form (fun t ↦ (0, t)) Prod.snd
  top : SideTrace form (fun t ↦ (1, t)) p.motion
  left : SideTrace form (fun s ↦ (s, 0)) Prod.snd
  right : SideTrace form (fun s ↦ (s, 1)) Prod.snd

/-- The first two coordinates are the base, followed by four blocks of
four coordinates for the ordered points. -/
abbrev Total := EuclideanSpace ℝ (Fin 18)

def parameter (z : Total) : Base := (z 0, z 1)

def vertex (z : Total) (i : Fin 4) : E :=
  WithLp.toLp 2 fun j : Fin 4 ↦ z ⟨2 + 4 * i.val + j.val, by omega⟩

/-- Projection onto an edge in the order 01, 02, 03, 12, 13, 23. -/
def edgeProjection (e : Fin 6) (z : Total) : PairChart :=
  (parameter z, vertex z (![0, 0, 0, 1, 1, 2] e), vertex z (![1, 2, 3, 2, 3, 3] e))

def configurations : Set Total :=
  {z | parameter z ∈ square ∧ Function.Injective (vertex z)}

/-- The coefficient of the ordered exterior product on the positively
oriented Euclidean basis. The factor (3!)⁻⁶ is included in edgeWedge. -/
def density (η : ThreeForm PolarChart) (z : Total) : ℝ :=
  DiskGraphForms.edgeWedge (fun e : Fin 6 ↦ pull (edgeProjection e) (interior η) z)
    (fun i : Fin 6 × Fin 3 ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i))

/-- The scalar integral of the six edge forms in the first chart. -/
def Propagator.integral {p : SmoothLoop} (w : Propagator p) : ℝ :=
  ∫ z in configurations, density w.form z

end

end Submission.Lib.TetrahedronIntegral
