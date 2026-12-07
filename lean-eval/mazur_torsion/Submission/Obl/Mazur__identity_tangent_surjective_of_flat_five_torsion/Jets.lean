import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Division
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Lift
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open AlgebraicGeometry CategoryTheory Limits MonObj Infinitesimal
open Submission.Lib.PointedAlbanese
universe u
noncomputable section
variable {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
/-- Lift (1,a) to the smooth division group with integral infinitesimal
coefficients. Its first projection is divisible by n, and cancellation of n
then identifies the image of the quotient with the second projection. -/
theorem lift_jet_of_smooth_division {J A : AbelianScheme (Spec (.of R))}
    (f : J.group.X ⟶ A.group.X) (hf : IsMonHom f) (n : ℕ)
    (hs : Smooth (divisionGroup f hf n).X.hom) (v : R →ₗ[R] M) (hv : Function.Surjective v)
    (hi : Function.Injective (n • (LinearMap.id : R →ₗ[R] R)))
    (hker : ∀ r, v r = 0 → r ∈ Set.range (n • (LinearMap.id : R →ₗ[R] R)))
    (hn : n • (LinearMap.id : M →ₗ[R] M) = 0)
    (a : thickening sR M ⟶ A.group.X) (ha : zeroSection sR ≫ a = 1) :
    ∃ j : thickening sR M ⟶ J.group.X, zeroSection sR ≫ j = 1 ∧ j ≫ f = a := by
  let := A.commutative
  let K := division_isPullback f hf n
  let i := n • (LinearMap.id : R →ₗ[R] R)
  let q := divisionFst f hf n
  let r := divisionSnd f hf n
  have ha₀ : a ^ n = 1 := by
    rw [pow_eq_change sR a ha, hn, change_zero, Category.assoc, ha, comp_one]
  have hp : (1 : thickening sR M ⟶ J.group.X) ≫ f = a ≫ (mult A n).hom.hom := by
    simp [mult, comp_pow, ha₀]
  let z := K.lift 1 a hp
  have hq : z ≫ q = 1 := K.lift_fst ..
  have hr : z ≫ r = a := K.lift_snd ..
  obtain ⟨b, hb⟩ := lift_smooth hs v hv z
  have hvq : change sR v ≫ b ≫ q = 1 := by rw [← Category.assoc, hb, hq]
  have hvr : change sR v ≫ b ≫ r = a := by rw [← Category.assoc, hb, hr]
  have hq₀ : zeroSection sR ≫ b ≫ q = 1 := by
    simpa using congrArg (zeroSection sR ≫ ·) hvq
  have hr₀ : zeroSection sR ≫ b ≫ r = 1 := by
    simpa [ha] using congrArg (zeroSection sR ≫ ·) hvr
  obtain ⟨j, hj⟩ := factor_change v i hi hker (b ≫ q) (by
    rw [hvq, change_zero, Category.assoc, hq₀, comp_one])
  have hj₀ : zeroSection sR ≫ j = 1 := by
    simpa [hq₀] using congrArg (zeroSection sR ≫ ·) hj
  have hp' : (b ≫ q) ≫ f = (b ≫ r) ^ n := by
    rw [Category.assoc, show q ≫ f = r ≫ (mult A n).hom.hom from K.w, ← Category.assoc]
    simp [mult, comp_pow]
  have hej : j ≫ f = b ≫ r := by
    apply change_injective i hi
    rw [← Category.assoc, hj, hp', pow_eq_change sR _ hr₀]
  exact ⟨change sR v ≫ j, by simpa using hj₀, by rw [Category.assoc, hej, hvr]⟩
end
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
