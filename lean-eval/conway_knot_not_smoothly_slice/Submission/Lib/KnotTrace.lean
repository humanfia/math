import ChallengeDeps
import Mathlib

-- Adapted from: here:root
-- The transverse disk fields come from x0001,
-- Submission/Obl/Root/SliceDisk.lean, commit c30e376.
namespace Submission.Lib.KnotTrace

open LeanEval.KnotTheory

abbrev Plane := ℝ × ℝ
abbrev FourSpace := R3 × ℝ
abbrev TraceSpace := EuclideanSpace ℝ (Fin 9)

/-- A smooth slicing disk transverse to the boundary of the half-space.
The outward radial vector has strictly negative height derivative. -/
structure TransverseSliceDisk (J : Knot) where
  disk : Plane → FourSpace
  smooth : ContDiff ℝ (⊤ : ℕ∞) disk
  injOn : Set.InjOn disk disk2
  height_nonneg : ∀ p ∈ disk2, 0 ≤ (disk p).2
  height_zero : ∀ p ∈ disk2, (disk p).2 = 0 ↔ p ∈ circle1
  immersion : ∀ p ∈ disk2, Function.Injective (fderiv ℝ disk p)
  boundary : (fun p => (disk p).1) '' circle1 = Set.range J.curve
  transverse : ∀ p ∈ circle1, fderiv ℝ (fun q => (disk q).2) p p < 0

/-- Euclidean radius on the real coordinate pair used for the two handle disks. -/
noncomputable def radius (p : Plane) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

def zeroHandle : Set FourSpace := {p | p.2 < 0}

def twoHandle : Set (Plane × Plane) := {p | radius p.1 < 2 ∧ radius p.2 < 1}

def overlap : Set (Plane × Plane) := {p ∈ twoHandle | 1 < radius p.1}

/-- The angular and normal coordinates give the solid torus in the attaching
three-space. The radial coordinate gives its collar depth in the 0-handle. -/
noncomputable def attach (tube : Plane × Plane → R3) (p : Plane × Plane) : FourSpace :=
  (tube ((radius p.1)⁻¹ • p.1, p.2), 1 - radius p.1)

/-- On a slightly larger tube the collar coordinates form a smooth
injective local diffeomorphism. The core is the given knot. The difference
map for the core and a parallel copy extends to a solid torus in punctured
three-space, which expresses vanishing of their linking number. -/
def IsZeroFraming (J : Knot) (tube : Plane × Plane → R3) : Prop :=
  let collar : Set (Plane × Plane) :=
    {p | 1 / 2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}
  ContDiffOn ℝ (⊤ : ℕ∞) (attach tube) collar ∧
  Set.InjOn (attach tube) collar ∧
  (∀ p ∈ collar, Function.Injective (fderiv ℝ (attach tube) p)) ∧
  (fun u => tube (u, 0)) '' circle1 = Set.range J.curve ∧
  ∃ g : Plane × Plane → R3, ContinuousOn g (disk2 ×ˢ circle1) ∧
    (∀ p ∈ disk2 ×ˢ circle1, g p ≠ 0) ∧
    ∀ u ∈ circle1, ∀ v ∈ circle1, g (u, v) = tube (u, 0) - tube (v, (1 / 2, 0))

def IsChartOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (f : E → TraceSpace) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧
    ∀ p ∈ U, Function.Injective (fderiv ℝ f p)

/-- The interior of a zero-trace, presented by its two open handle charts
in a common Euclidean ambient space. Equality on the overlap specifies
both the attaching map and the entire intersection of the chart images. -/
def IsZeroTrace (J : Knot) (T : Set TraceSpace) : Prop :=
  ∃ (tube : Plane × Plane → R3)
      (b : FourSpace → TraceSpace) (h : Plane × Plane → TraceSpace),
    IsZeroFraming J tube ∧
    IsChartOn zeroHandle b ∧ IsChartOn twoHandle h ∧
    T = b '' zeroHandle ∪ h '' twoHandle ∧
    IsOpen (Subtype.val ⁻¹' (b '' zeroHandle) : Set T) ∧
    IsOpen (Subtype.val ⁻¹' (h '' twoHandle) : Set T) ∧
    ∀ a ∈ zeroHandle, ∀ p ∈ twoHandle,
      b a = h p ↔ p ∈ overlap ∧ a = attach tube p

/-- A smooth embedding of the trace interior into standard four-space.
The two restricted maps need only be smooth on their indicated domains. -/
def EmbedsInFour (T : Set TraceSpace) : Prop :=
  ∃ (f : TraceSpace → FourSpace) (g : FourSpace → TraceSpace),
    ContDiffOn ℝ (⊤ : ℕ∞) f T ∧ ContDiffOn ℝ (⊤ : ℕ∞) g (f '' T) ∧
      Set.LeftInvOn g f T

end Submission.Lib.KnotTrace
