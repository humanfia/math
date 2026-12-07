import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FiniteOverring
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.CoverFunctions
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
open AlgebraicGeometry CategoryTheory Limits TensorProduct
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__prime_level_chart_compactification
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FiniteOverring.ring FiniteOverring.alg FiniteOverring.finite FiniteOverring.free
set_option backward.isDefEq.respectTransparency false
universe u
variable {R k B : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
  [Field k] [Algebra R k] [CharP k 5] [CommRing B] [Algebra R B]
  [Module.Free R B] [Module.Finite R B]
/-- A finite collection of functions on the closed cover, restricted to the
marked fiber, specializes to its marked values in one finite free overring. -/
theorem overring_of_extending_functions {X : Scheme.{u}} [IsIntegral X]
    (m : X ⟶ Proj (grading R)) [IsFinite m] [IsSchemeTheoreticallyDominant m]
    [IsIso (m ≫ structureMap R).appTop] (ε : B →ₐ[R] R)
    (u : Spec (.of B) ⟶ X)
    (hu : u ≫ m ≫ structureMap R = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hrange : ⊤ ≤ u ⁻¹ᵁ (m ⁻¹ᵁ coordOpen R 1))
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
    (hker : ∀ W : X.Opens, IsAffineOpen W → RingHom.ker (j.app W).hom = Ideal.span {(5 : Γ(X,W))})
    (v : Spec (.of (k ⊗[R] B)) ⟶ Y)
    (hsq : v ≫ j = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[R] k ⊗[R] B).toRingHom) ≫ u)
    {ι : Type*} [Finite ι] (φ : ι → k ⊗[R] B) (χ : ι → k)
    (hχ : ∀ i x, (1:k) ⊗ₜ[R] x = φ i → algebraMap R k (ε x) = χ i)
    (hext : ∀ i, ∃ b : Γ(Y,⊤), (Scheme.ΓSpecIso (.of (k ⊗[R] B))).hom (v.appTop b) = φ i) :
    ∃ D : FiniteOverring R B, ∀ i,
      Algebra.TensorProduct.map (AlgHom.id k k) D.inclusion (φ i) =
        algebraMap k (k ⊗[R] D.carrier) (χ i) := by
  choose b hb using hext
  choose x hx hx' using fun i => bounded_lift_at_fiber m ε u hu hrange j hker
    (Algebra.TensorProduct.includeRight : B →ₐ[R] k ⊗[R] B).toRingHom v hsq (b i)
  obtain ⟨D, hD⟩ := exists_finite_overring (R := R) _ hx'
  refine ⟨D, fun i => ?_⟩
  have he : (1:k) ⊗ₜ[R] x i = φ i := (hx i).trans (hb i)
  rw [← hχ i _ he, ← he, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    ← IsScalarTower.algebraMap_apply R k (k ⊗[R] D.carrier), Algebra.TensorProduct.algebraMap_apply']
  obtain ⟨w,hw⟩ := hD i
  rw [map_sub, D.inclusion.commutes] at hw
  let q := (Algebra.TensorProduct.includeRight : D.carrier →ₐ[R] k ⊗[R] D.carrier)
  change q _ = q _
  rw [← sub_eq_zero, ← map_sub q, hw, map_mul, map_ofNat,
    ← map_ofNat (algebraMap k (k ⊗[R] D.carrier)) 5, show (5:k) = 0 from CharP.cast_eq_zero k 5,
    map_zero, zero_mul]
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverlapPowers
