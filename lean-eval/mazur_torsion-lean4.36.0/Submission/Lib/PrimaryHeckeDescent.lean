-- Adapted from: here:o087
import Submission.Lib.PrimeEisensteinQuotient
namespace Submission.Lib.PrimaryHeckeDescent
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors
noncomputable section
abbrev Galois := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
/-- Base field automorphisms act on algebraic geometric points by pullback. -/
def galois (A : AbelianScheme baseQ) (σ : Galois) :
    geometricGroup A →+ geometricGroup A := by
  let j : Over.mk (geometricPoint ℚ) ⟶ Over.mk (geometricPoint ℚ) :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes)))
  exact ((yonedaGrpObj A.group.X).map j.op).hom.toAdditive
/-- A connected quotient of the prime-level Jacobian with exact rational
Hecke field of scalars; denominators in the image may be cleared by integers. -/
structure FieldFactor {p : ℕ} (M : Model p) where
  A : AbelianScheme baseQ
  q : M.J.group ⟶ A.group
  onto : Surjective q.hom.hom.left
  connected : GeometricallyConnected q.hom.hom.left
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  character : M.T →+* F
  lift_multiple : ∀ y : F, ∃ (u : M.T) (n : ℕ), 0 < n ∧ y*(n : F) = character u
  action : M.T →+* AddMonoid.End (geometricGroup A)
  compatible : ∀ t x, action t (onPoints q x) = onPoints q (M.action t x)
  exact_kernel : ∀ t, action t = 0 ↔ character t = 0
  endomorphism : ∀ t, ∃ f : A.group ⟶ A.group, action t = onPoints f
attribute [scoped instance] FieldFactor.field FieldFactor.numberField
/-- An integral Hecke scalar whose isogeny is supported at one residual prime. -/
structure PrimaryIsogeny {p : ℕ} {M : Model p} (D : FieldFactor M) (ℓ : ℕ) where
  t : M.T
  h : D.A.group ⟶ D.A.group
  realizes : D.action t = onPoints h
  finite : IsFinite h.hom.hom.left
  onto : Surjective h.hom.hom.left
  prime : Ideal D.character.range
  maximal : prime.IsMaximal
  residue : Finite (D.character.range ⧸ prime)
  over_prime : (ℓ : D.character.range) ∈ prime
  nonzero : D.character t ≠ 0
  in_prime : D.character.rangeRestrict t ∈ prime
  divides_power : ∃ n : ℕ, D.character.rangeRestrict t ∣ (ℓ : D.character.range)^n
  contains_power : ∃ k : ℕ, prime^k ≤ Ideal.span {D.character.rangeRestrict t}
/-- Two successive geometric kernel subgroups differ by the constant
group of order ℓ or by the ℓth roots of unity with their natural Galois action. -/
def IsLayer {A : AbelianScheme baseQ} (ℓ : ℕ) (L U : AddSubgroup (geometricGroup A)) : Prop :=
  L ≤ U ∧ (∀ σ : Galois, ∀ x ∈ U, galois A σ x ∈ U) ∧
    ((∃ f : U →+ ZMod ℓ, Function.Surjective f ∧
      (∀ x : U, f x = 0 ↔ x.val ∈ L) ∧
      ∀ (σ : Galois) (x y : U), y.val = galois A σ x.val → f y = f x) ∨
    (∃ f : U →+ Additive (rootsOfUnity ℓ (AlgebraicClosure ℚ)), Function.Surjective f ∧
      (∀ x : U, f x = 0 ↔ x.val ∈ L) ∧
      ∀ (σ : Galois) (x y : U), y.val = galois A σ x.val →
        ((f y).toMul.val : AlgebraicClosure ℚ) = σ ((f x).toMul.val : AlgebraicClosure ℚ)))
/-- A filtration of the entire geometric kernel, including higher prime powers. -/
def HasKernelFlag {A : AbelianScheme baseQ} (h : A.group ⟶ A.group) (ℓ : ℕ) : Prop :=
  ∃ n : ℕ, ∃ V : ℕ → AddSubgroup (geometricGroup A),
    V 0 = ⊥ ∧ V n = (onPoints h).ker ∧ ∀ i < n, IsLayer ℓ (V i) (V (i+1))
end
end Submission.Lib.PrimaryHeckeDescent
