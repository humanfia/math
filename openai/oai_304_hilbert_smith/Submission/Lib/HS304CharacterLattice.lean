-- Adapted from: here:o028
import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Lib.HS304FiniteAlgebra

/-!
# Interfaces for integral character measures and sphere comparison

These are definitions, not assertions that the sheaf/Witt constructions
exist. A realization must supply the integral groups, all exact diagrams,
the coefficient map and the character measures together. The independent
comparison argument can then bound the image of that same integral group.

The pole-cover diagrams are those of Section 4 of the supplied paper. The
character measure is the finitely additive integral class associated with
arbitrary subsets of the full p-primary character group, before choosing
a finite partition or a denominator.
-/

namespace Submission.Lib.HS304CharacterLattice

universe u

/-- A comparison of two integral groups. Neither group is assumed torsion-free. -/
structure Comparison where
  source : AddCommGrpCat.{u}
  target : AddCommGrpCat.{u}
  map : source →+ target

/-- Two five-term exact rows and their commuting vertical comparisons. -/
structure FiveTerm (c₁ c₂ c₃ c₄ c₅ : Comparison.{u}) where
  a₁ : c₁.source →+ c₂.source
  a₂ : c₂.source →+ c₃.source
  a₃ : c₃.source →+ c₄.source
  a₄ : c₄.source →+ c₅.source
  b₁ : c₁.target →+ c₂.target
  b₂ : c₂.target →+ c₃.target
  b₃ : c₃.target →+ c₄.target
  b₄ : c₄.target →+ c₅.target
  comm₁ : ∀ x, b₁ (c₁.map x) = c₂.map (a₁ x)
  comm₂ : ∀ x, b₂ (c₂.map x) = c₃.map (a₂ x)
  comm₃ : ∀ x, b₃ (c₃.map x) = c₄.map (a₃ x)
  comm₄ : ∀ x, b₄ (c₄.map x) = c₅.map (a₄ x)
  exactA₁ : Function.Exact a₁ a₂
  exactA₂ : Function.Exact a₂ a₃
  exactA₃ : Function.Exact a₃ a₄
  exactB₁ : Function.Exact b₁ b₂
  exactB₂ : Function.Exact b₂ b₃
  exactB₃ : Function.Exact b₃ b₄

/-- Dense open-cover comparison: both horizontal kernels and cokernels
are annihilated by two. -/
structure DenseSquare (left right : Comparison.{u}) where
  sourceMap : left.source →+ right.source
  targetMap : left.target →+ right.target
  comm : ∀ x, right.map (sourceMap x) = targetMap (left.map x)
  sourceBound : Submission.Lib.HS304FiniteAlgebra.HasExponentBound sourceMap 2
  targetBound : Submission.Lib.HS304FiniteAlgebra.HasExponentBound targetMap 2

/-- One pole-cover induction step, with every Witt degree present. -/
structure PoleStep (lower upper : ℤ → Comparison.{u}) where
  point : ℤ → Comparison.{u}
  pointBound : ∀ r,
    Submission.Lib.HS304FiniteAlgebra.HasExponentBound (point r).map 1
  punctured : ℤ → Comparison.{u}
  relative : ℤ → Comparison.{u}
  first : ∀ r, FiveTerm (lower r) (point r) (punctured r)
    (lower (r - 1)) (point (r - 1))
  middle : ∀ r, DenseSquare (punctured r) (relative r)
  last : ∀ r, FiveTerm (relative (r + 1)) (point r) (upper r)
    (relative r) (point (r - 1))

/-- Sphere comparisons, their point base case and their actual pole-cover
exact diagrams. No finite exponent bound is a field of this structure. -/
structure SphereSystem where
  entry : ℕ → ℤ → Comparison.{u}
  base : ∀ r,
    Submission.Lib.HS304FiniteAlgebra.HasExponentBound (entry 0 r).map 1
  step : ∀ n, PoleStep (entry n) (entry (n + 1))

/-- Finite additivity on the Boolean algebra of all character subsets. -/
def IsFinitelyAdditive {Γ : Type*} {A : Type*} [AddCommGroup A]
    (μ : Set Γ → A) : Prop :=
  μ ∅ = 0 ∧ ∀ D E : Set Γ, Disjoint D E → μ (D ∪ E) = μ D + μ E

/-- An integral spectral measure on the full character set for every compact
chart. The same measure works for all finite character partitions. Its
covariance is asserted after applying the rational orientation coefficient,
allowing torsion in the integral group. -/
def CharacterMeasures (j : ℕ) (A : AddCommGrpCat.{u}) (ρ : A →+ ℚ) : Prop :=
  (fun (S : Type) [TopologicalSpace S]
      (e : OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3))) ≃ₜ S)
      (deg : C(S, S) → ℤ) =>
    ∀ (p : ℕ) [Fact p.Prime]
      (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))) (_hW : IsOpen W),
      IsConnected W →
      ∀ [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W]
        [AddAction (PadicInt p) (OnePoint W)]
        [ContinuousVAdd (PadicInt p) (OnePoint W)]
        [TopologicalSpace.MetrizableSpace (OnePoint W)],
      (fun (Y : Type) [TopologicalSpace Y] (q : C(OnePoint W, Y)) =>
        ∀ [TopologicalSpace.MetrizableSpace Y],
        (∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = b +ᵥ x) →
        (∀ (b : PadicInt p) (x : W),
          b +ᵥ OnePoint.some x = OnePoint.some (b +ᵥ x)) →
        (∀ b : PadicInt p,
          b +ᵥ (OnePoint.infty : OnePoint W) = OnePoint.infty) →
        ∀ c : C(S, OnePoint W),
        (∀ x : W, c (e (OnePoint.some (x : EuclideanSpace ℝ (Fin (2 * j + 3))))) =
          OnePoint.some x) →
        (∀ x : EuclideanSpace ℝ (Fin (2 * j + 3)), x ∉ W →
          c (e (OnePoint.some x)) = OnePoint.infty) →
        c (e OnePoint.infty) = OnePoint.infty →
        ∃ μ : C(Y, S) → Set (CommGroup.primaryComponent Circle p) → A,
          (∀ t, IsFinitelyAdditive (μ t)) ∧
          (∀ t, ρ (μ t Set.univ) = 4 * (deg ((t.comp q).comp c) : ℚ)) ∧
          (∀ t₀ t₁ : C(Y, S), t₀.Homotopic t₁ →
            ∀ D : Set (CommGroup.primaryComponent Circle p), μ t₀ D = μ t₁ D) ∧
          (∀ (D : C(S, S)) (t : C(Y, S))
              (E : Set (CommGroup.primaryComponent Circle p)),
            ρ (μ (D.comp t) E) = (deg D : ℚ) * ρ (μ t E)) ∧
          (∀ k : ℕ, 0 < k → ∀ (V : Set Y) (h : C(Y, S)),
            (IsOpen V ∧ V.Nonempty ∧ q OnePoint.infty ∉ V ∧
              (∃ β : W → ZMod (p ^ k),
                IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict β) ∧
                ∀ (b : PadicInt p) (w : W), q (OnePoint.some w) ∈ V →
                  β (b +ᵥ w) = β w + PadicInt.toZModPow k b)) →
            (∀ y : Y, y ∉ V → h y = h (q OnePoint.infty)) →
            ∀ (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
              (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)),
              μ h ((fun z => χ a * z) '' E) = μ h E))
        (Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W)))
        (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) (OnePoint W)))
    (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))
    (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2))
    (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2))

/-- The common realization needed before the quantitative sphere argument.
Its comparison image has integral signature, but its whole continuous image
has no denominator bound asserted here. -/
def IntegralRealization (j : ℕ) : Prop :=
  ∃ T : SphereSystem.{u},
    ∃ ρ : (T.entry (2 * j + 3) (2 * j + 3)).target →+ ℚ,
      (∀ x : (T.entry (2 * j + 3) (2 * j + 3)).source,
        ∃ z : ℤ, ρ ((T.entry (2 * j + 3) (2 * j + 3)).map x) = z) ∧
      CharacterMeasures j (T.entry (2 * j + 3) (2 * j + 3)).target ρ

end Submission.Lib.HS304CharacterLattice
