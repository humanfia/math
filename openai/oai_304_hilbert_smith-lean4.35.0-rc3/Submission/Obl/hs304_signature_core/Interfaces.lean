import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces

/-!
# Compact chart tests and rational character coordinates

These are definitions only. A compact chart has an actual Euclidean open
domain, an action with homeomorphic square roots, its compactification, and
the geometric collapse from the ambient sphere. It need not be faithful.
The signature interface states the fixed-denominator character theorem;
this module does not assert that it is true.
-/

namespace Submission.Obl.hs304_signature_core.Interfaces

noncomputable section

abbrev Ambient (j : ℕ) := EuclideanSpace ℝ (Fin (2 * j + 3))

abbrev Sphere (j : ℕ) := Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)

noncomputable def sphereModel (j : ℕ) : OnePoint (Ambient j) ≃ₜ Sphere j :=
  Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)

noncomputable def degree (j : ℕ) (f : C(Sphere j, Sphere j)) : ℤ :=
  Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f

abbrev Orbit (p : ℕ) [Fact p.Prime] (X : Type) (act : AddAction (PadicInt p) X) :=
  letI := act
  Quotient (AddAction.orbitRel (PadicInt p) X)

def projection (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
    (act : AddAction (PadicInt p) X) : C(X, Orbit p X act) :=
  letI := act
  ⟨Quotient.mk'', continuous_quot_mk⟩

/-- Geometric data for character classes, without faithfulness, a chosen test,
or any condition on its degree. Square roots encode the orientation reduction.
The collapse is the identity on the actual open domain and infinity elsewhere.
-/
structure CompactChart (p j : ℕ) [Fact p.Prime] where
  domain : Set (Ambient j)
  isOpen_domain : IsOpen domain
  isConnected_domain : IsConnected domain
  action : AddAction (PadicInt p) domain
  continuous_action :
    @ContinuousVAdd (PadicInt p) domain action.toVAdd inferInstance inferInstance
  square_action : ∀ a : PadicInt p, ∃ r : domain ≃ₜ domain,
    ∀ x : domain, r (r x) = action.vadd a x
  compactAction : AddAction (PadicInt p) (OnePoint domain)
  continuous_compactAction :
    @ContinuousVAdd (PadicInt p) (OnePoint domain) compactAction.toVAdd
      inferInstance inferInstance
  compactAction_some : ∀ (a : PadicInt p) (x : domain),
    compactAction.vadd a (OnePoint.some x) = OnePoint.some (action.vadd a x)
  compactAction_infty : ∀ a : PadicInt p,
    compactAction.vadd a OnePoint.infty = OnePoint.infty
  metrizable_compact : TopologicalSpace.MetrizableSpace (OnePoint domain)
  metrizable_orbit :
    TopologicalSpace.MetrizableSpace (Orbit p (OnePoint domain) compactAction)
  collapse : C(Sphere j, OnePoint domain)
  collapse_some : ∀ x : domain,
    collapse (sphereModel j (OnePoint.some (x : Ambient j))) = OnePoint.some x
  collapse_outside : ∀ x : Ambient j, x ∉ domain →
    collapse (sphereModel j (OnePoint.some x)) = OnePoint.infty
  collapse_infty : collapse (sphereModel j OnePoint.infty) = OnePoint.infty

namespace CompactChart

variable {p j : ℕ} [Fact p.Prime]

abbrev Space (M : CompactChart p j) := Orbit p (OnePoint M.domain) M.compactAction

def q (M : CompactChart p j) : C(OnePoint M.domain, M.Space) :=
  projection p (OnePoint M.domain) M.compactAction

def infinity (M : CompactChart p j) : M.Space := M.q OnePoint.infty

def Faithful (M : CompactChart p j) : Prop :=
  ∀ a : PadicInt p, a ≠ 0 → ∃ x : M.domain, M.action.vadd a x ≠ x

/-- The test lifted to the ambient sphere by the geometric collapse. -/
def sphereTest (M : CompactChart p j) (a : C(M.Space, Sphere j)) :
    C(Sphere j, Sphere j) := (a.comp M.q).comp M.collapse

/-- A quotient test whose pullback is homotopic to a round ball pinch. -/
def Pinching (M : CompactChart p j) (a : C(M.Space, Sphere j)) : Prop :=
  ∃ (z : Ambient j) (r : ℝ), 0 < r ∧ Metric.closedBall z r ⊆ M.domain ∧
    ∃ f : C(OnePoint M.domain, OnePoint (Ambient j)),
      (∀ w : M.domain, f (OnePoint.some w) =
        Submission.Seed.HSPort.hs_newman.ballCollapse z r (w : Ambient j)) ∧
      f OnePoint.infty = OnePoint.infty ∧
      (a.comp M.q).Homotopic ((sphereModel j : C(OnePoint (Ambient j), Sphere j)).comp f)

/-- An open quotient region with an equivariant finite cyclic sheet label.
The label on the whole domain is arbitrary off the inverse image of the region.
-/
def SheetRegion (M : CompactChart p j) (k : ℕ) (V : Set M.Space) : Prop :=
  IsOpen V ∧ V.Nonempty ∧ M.infinity ∉ V ∧
    ∃ β : M.domain → ZMod (p ^ k),
      IsLocallyConstant ({w : M.domain | M.q (OnePoint.some w) ∈ V}.domRestrict β) ∧
      ∀ (a : PadicInt p) (w : M.domain), M.q (OnePoint.some w) ∈ V →
        β (M.action.vadd a w) = β w + PadicInt.toZModPow k a

def Concentrated (M : CompactChart p j) (t : C(M.Space, Sphere j))
    (V : Set M.Space) : Prop :=
  ∀ y : M.Space, y ∉ V → t y = t M.infinity

end CompactChart

/-- Rational coordinates of integral character classes for one finite cyclic
partition. The fixed `L` bounds the coordinates for every test, and covariance
uses the seed's integral homological degree. This interface includes the local
sheet-isometry theorem, rather than assuming any integral idempotent splitting.
-/
structure CharacterData {p j : ℕ} [Fact p.Prime] (M : CompactChart p j)
    (k L : ℕ) where
  value : C(M.Space, Sphere j) → Fin (p ^ k) → ℚ
  integral : ∀ (t : C(M.Space, Sphere j)) (i : Fin (p ^ k)),
    ∃ z : ℤ, (L : ℚ) * value t i = z
  sum : ∀ t : C(M.Space, Sphere j),
    (∑ i, value t i) = 4 * (degree j (M.sphereTest t) : ℚ)
  homotopy : ∀ t₀ t₁ : C(M.Space, Sphere j), t₀.Homotopic t₁ →
    ∀ i : Fin (p ^ k), value t₀ i = value t₁ i
  covariance : ∀ (D : C(Sphere j, Sphere j)) (t : C(M.Space, Sphere j))
    (i : Fin (p ^ k)), value (D.comp t) i = (degree j D : ℚ) * value t i
  equal_concentrated : ∀ (V : Set M.Space) (t : C(M.Space, Sphere j)),
    M.SheetRegion k V → M.Concentrated t V →
    ∀ i l : Fin (p ^ k), value t i = value t l

/-- The combined conclusion of Sections 2--4 and 6. The denominator is chosen
from the sphere dimension before the prime, chart, partition, or test.
-/
def CharacterTheory : Prop :=
  ∀ j : ℕ, ∃ L : ℕ, 0 < L ∧
    ∀ (p : ℕ) [Fact p.Prime] (M : CompactChart p j) (k : ℕ),
      0 < k → Nonempty (CharacterData M k L)

end

end Submission.Obl.hs304_signature_core.Interfaces
