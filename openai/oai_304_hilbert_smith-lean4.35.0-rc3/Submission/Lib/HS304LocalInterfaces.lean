-- Adapted from: here:o004
-- Definitions extracted from this obligation; pinch and degree use the seed library.
import Mathlib
import ChallengeDeps
import Submission.Seed.HSPort.hs_newman.BallCollapse
import Submission.Seed.HSPort.hs_newman.Degree

/-!
# Interfaces for the local tests in the Hilbert--Smith argument

These are proposition definitions, with no assertion that any interface is
inhabited. They allow the independent topology results in Section 5 of the
provided paper to be hypotheses of the remaining signature argument.

The pinch and degree conventions are those already proved in the seed
library. The four toolkit predicates restate the hypotheses of o004.
-/

namespace Submission.Lib.HS304LocalInterfaces

/-- The standard sphere of dimension `d`. -/
abbrev Sphere (d : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

/-- The Haar averaging statement supplied by the local toolkit. -/
def Averaging : Prop :=
  ∀ (K X : Type) [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [AddAction K X] [ContinuousVAdd K X] (d : ℕ) (f : C(X, Sphere d)),
    (∀ (a : K) (x : X),
      dist (f (a +ᵥ x) : EuclideanSpace ℝ (Fin (d + 1)))
        (f x : EuclideanSpace ℝ (Fin (d + 1))) < 1 / 2) →
    ∃ g : C(X, Sphere d),
      (∀ (a : K) (x : X), g (a +ᵥ x) = g x) ∧
      Nonempty (ContinuousMap.HomotopyRel f g {x : X | ∀ a : K, f (a +ᵥ x) = f x})

/-- The homotopy extension statement supplied by the local toolkit. -/
def SphereHomotopyExtension : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] (F : Set Y), IsClosed F →
    ∀ (d : ℕ) (f : C(Y, Sphere d)) (H : C(↥unitInterval × ↥F, Sphere d)),
      (∀ y : ↥F, H (0, y) = f (y : Y)) →
      ∃ H' : C(↥unitInterval × Y, Sphere d),
        (∀ y : Y, H' (0, y) = f y) ∧
        ∀ (t : ↥unitInterval) (y : ↥F), H' (t, (y : Y)) = H (t, y)

/-- The equivariant finite-label statement supplied by the local toolkit. -/
def FiniteSheets : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [TopologicalSpace W] [T2Space W]
    [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W]
    [FaithfulVAdd (PadicInt p) W] (k : ℕ),
    ∃ (U : Set W) (β : W → ZMod (p ^ k)),
      IsOpen U ∧ U.Nonempty ∧
      (∀ (a : PadicInt p), ∀ x ∈ U, a +ᵥ x ∈ U) ∧
      IsLocallyConstant (U.restrict β) ∧
      ∀ (a : PadicInt p), ∀ x ∈ U,
        β (a +ᵥ x) = β x + PadicInt.toZModPow k a

/-- The compact orbit-space statement supplied by the local toolkit. -/
def CompactOrbitSpaces : Prop :=
  ∀ (K X : Type) [AddGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [AddAction K X] [ContinuousVAdd K X],
    CompactSpace (Quotient (AddAction.orbitRel K X)) ∧
      TopologicalSpace.MetrizableSpace (Quotient (AddAction.orbitRel K X))

/-- Exactly the conjunction assumed by the frozen local-exclusion theorem. -/
def LocalToolkit : Prop :=
  Averaging ∧ SphereHomotopyExtension ∧ FiniteSheets ∧ CompactOrbitSpaces

/-- Extending an action to the one-point compactification, including joint
continuity at infinity and metrizability of the compactification. -/
def Compactification : Prop :=
  ∀ (K X : Type) [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [AddAction K X] [ContinuousVAdd K X],
    ∃ act : AddAction K (OnePoint X),
      @ContinuousVAdd K (OnePoint X) act.toVAdd inferInstance inferInstance ∧
      (∀ (a : K) (x : X), act.vadd a (OnePoint.some x) = OnePoint.some (a +ᵥ x)) ∧
      (∀ a : K, act.vadd a OnePoint.infty = OnePoint.infty) ∧
      TopologicalSpace.MetrizableSpace (OnePoint X)

/-- Two ball pinches can be transported inside a connected Euclidean open set,
through a homotopy whose support stays in one compact subset. -/
def PinchTransport : Prop :=
  ∀ (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen W → IsConnected W →
    ∀ (z₀ z₁ : EuclideanSpace ℝ (Fin d)) (r₀ r₁ : ℝ),
      0 < r₀ → 0 < r₁ →
      Metric.closedBall z₀ r₀ ⊆ W → Metric.closedBall z₁ r₁ ⊆ W →
      ∀ f₀ f₁ : C(OnePoint ↥W, OnePoint (EuclideanSpace ℝ (Fin d))),
        (∀ w : ↥W, f₀ (OnePoint.some w) =
          Submission.Seed.HSPort.hs_newman.ballCollapse z₀ r₀ (w : EuclideanSpace ℝ (Fin d))) →
        (∀ w : ↥W, f₁ (OnePoint.some w) =
          Submission.Seed.HSPort.hs_newman.ballCollapse z₁ r₁ (w : EuclideanSpace ℝ (Fin d))) →
        f₀ OnePoint.infty = OnePoint.infty →
        f₁ OnePoint.infty = OnePoint.infty →
        ∃ H : ContinuousMap.Homotopy f₀ f₁,
          ∃ C : Set ↥W, IsCompact C ∧
            ∀ (t : ↥unitInterval) (x : OnePoint ↥W),
              x ∉ OnePoint.some '' C → H (t, x) = OnePoint.infty

/-- The continuous orbit projection, with its quotient topology. -/
def orbitMap (K X : Type) [AddGroup K] [TopologicalSpace X] [AddAction K X] :
    C(X, Quotient (AddAction.orbitRel K X)) :=
  ⟨Quotient.mk'', continuous_quot_mk⟩

/-- On odd spheres of dimension at least three, a nullhomotopy after orbit
pullback descends after a self-map of nonzero integral degree. The parameter
`j` gives sphere dimension `2*j+3`. No freeness or faithfulness is required. -/
def OrbitNullhomotopy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [TopologicalSpace E]
    [CompactSpace E] [TopologicalSpace.MetrizableSpace E]
    [AddAction (PadicInt p) E] [ContinuousVAdd (PadicInt p) E]
    (j : ℕ) (v : C(Quotient (AddAction.orbitRel (PadicInt p) E), Sphere (2 * j + 3))),
    (v.comp (orbitMap (PadicInt p) E)).Nullhomotopic →
    ∃ D : C(Sphere (2 * j + 3), Sphere (2 * j + 3)),
      Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) D ≠ 0 ∧
        (D.comp v).Nullhomotopic

end Submission.Lib.HS304LocalInterfaces
