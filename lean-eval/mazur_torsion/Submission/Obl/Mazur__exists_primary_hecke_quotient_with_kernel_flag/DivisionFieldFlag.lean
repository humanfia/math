import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionFieldRelations
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryFactorConstruction
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.TorsionFieldFlag
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionFieldRelations
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent Submission.Lib.CuspidalTorsion
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
noncomputable section
local instance (E : DivisionField) : NumberField E where
  to_charZero := inferInstance
  to_finiteDimensional := FiniteGaloisIntermediateField.finiteDimensional E
variable {p ℓ : ℕ} {M : Model p}
/-- One good-prime test on the Jacobian controls every geometric layer
of the primary isogeny, even when its exponent is greater than the prime. -/
theorem kernel_flag (F : Data M ℓ) (hℓ : ℓ.Prime) (D : FieldFactor M) (a : PrimaryIsogeny D ℓ)
    (eligible : ∀ (r : ℕ) (σ : Galois), (∀ x : geometricGroup M.J, ℓ • x = 0 →
      galois M.J σ (galois M.J σ x) + r • x = M.action (M.op r) (galois M.J σ x)) →
      D.character.rangeRestrict (M.op r) - (1+r : ℕ) ∈ a.prime) : HasKernelFlag a.h ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  apply PrimaryFrobenius.flag_of_elementary D a
  intro U hker hstable hkill
  let moduleU : Module (ZMod ℓ) U := AddCommGroup.zmodModule <| fun x ↦ Subtype.ext (hkill x.val x.property)
  have : Finite (boundedTorsion ℓ (geometricGroup D.A)) := finite_boundedTorsion D.A hℓ.ne_zero
  have : Finite U := Finite.of_injective
    (fun x : U ↦ (⟨x.val,hkill x.val x.property⟩ : boundedTorsion ℓ (geometricGroup D.A)))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun v : boundedTorsion ℓ (geometricGroup D.A) ↦ v.val) h))
  have finiteU : Module.Finite (ZMod ℓ) U := Module.Finite.of_finite
  obtain ⟨ρ,hρ⟩ := finite_representation F D hℓ.ne_zero U hstable hkill
  apply geometric_chain F U ρ hρ (EisensteinStep (F.primitive.autToPow ℚ)) (fun _ _ h ↦ h)
  exact @torsion_field_eisenstein_flag ℓ ⟨hℓ⟩ U _ moduleU F.E _ _ _ finiteU ρ F.z F.primitive F.bad
    (test F D a hℓ.ne_zero eligible U.subtype Subtype.val_injective
      (fun x ↦ hker x.property) (fun x ↦ hkill x.val x.property) ρ hρ)
/-- The primary field factor required for descent, from the Frobenius
relation on the prime torsion of a rational modular Albanese. -/
theorem exists_flagged_factor (F : Data M ℓ) (hℓ : ℓ.Prime) {B : AbelianScheme baseQ}
    (f : chartQ p ⟶ B.group.X)
    (hf : (Over.pullback genericInclusion).map (infinity p) ≫ f = 1)
    (hn : f ≠ 1) (hs : IsSimple B) (ht : HasPointOfOrder B ℓ) :
    ∃ (D : FieldFactor M) (a : PrimaryIsogeny D ℓ) (v : D.A.group ⟶ B.group),
      Surjective v.hom.hom.left ∧ Nontrivial (onPoints a.h).ker ∧ HasKernelFlag a.h ℓ := by
  obtain ⟨D,a,v,hv,hk,hc⟩ := PrimaryFactorConstruction.exists_primary_in_model M hℓ f hf hn hs ht
  exact ⟨D,a,v,hv,hk,kernel_flag F hℓ D a hc⟩
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionFieldRelations
