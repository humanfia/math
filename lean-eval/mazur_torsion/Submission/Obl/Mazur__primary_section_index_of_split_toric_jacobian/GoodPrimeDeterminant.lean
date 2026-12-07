import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LatticeDeterminant
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LieLattice
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.PrimeLocalTangent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
open AlgebraicGeometry CategoryTheory MonObj Kummer LatticeDeterminant
open Submission.Lib.PointedAlbanese
open scoped TensorProduct
noncomputable section
variable (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianScheme (Spec (.of (primeLocalRing ℓ))))
attribute [local instance] AbelianScheme.commutative
local notation "R" => (primeLocalRing ℓ)
local notation "T" => (LieModule A.group.X (primeLocalRing ℓ))
variable {F L : Type*} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
  [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
/-- If the terminal Hecke endomorphism on the rationalized tangent and character lattices
is given by the same field scalar, the tangent index divides the integral character index. -/
theorem tangent_index_dvd_character_index (d : ℕ) [SmoothOfRelativeDimension d A.group.X.hom]
    (hL : Module.finrank ℤ L = d) (f : A.group.X ⟶ A.group.X) [IsMonHom f]
    [AlgebraicGeometry.IsFinite f.left] [Surjective f.left]
    [Module F (ℚ ⊗[R] T)] [IsScalarTower ℚ F (ℚ ⊗[R] T)]
    [Module F (ℚ ⊗[ℤ] L)] [IsScalarTower ℚ F (ℚ ⊗[ℤ] L)]
    (a : F) (g : L →ₗ[ℤ] L) (hg : Function.Injective g)
    (ha : ∀ x, (lieMap (M := R) f).baseChange ℚ x = a • x)
    (hb : ∀ x, g.baseChange ℚ x = a • x) :
    (mapJets R f).range.index ∣ g.range.cardQuot := by
  have := primeLocalRing_dvr ℓ
  let b := (exists_lie_basis A.group.X d).some
  have := Module.Free.of_equiv b.symm
  have := Module.Finite.equiv b.symm
  let I := Ideal.span {(ℓ : ℤ)}
  have : IsLocalization I.primeCompl R := isLocalization_primeLocalRing ℓ I rfl
  have dim : Module.finrank R T = Module.finrank ℤ L := by
    rw [b.finrank_eq, Module.finrank_pi, Fintype.card_fin, hL]
  apply index_dvd_of_field_action I.primeCompl dim a (lieMap (M := R) f) _ g hg ha hb
  exact integral_tangent_injective A A f
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
