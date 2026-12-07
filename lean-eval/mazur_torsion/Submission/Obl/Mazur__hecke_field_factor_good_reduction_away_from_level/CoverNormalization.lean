-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Lib.FiniteCurveDescent.Normalization
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.CoverDescent
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
noncomputable section
open Submission.Lib.FiniteCurveDescent
open Polynomial Submission.Obl.Mazur__normalized_finite_j_open_smooth
open scoped TensorProduct nonZeroDivisors
universe u
set_option backward.isDefEq.respectTransparency false in
/-- If a finite smooth parameter chart carries a monic separable equation whose splitting
field contains the target field, then the target normalization has reduced normal fibers.
No restriction on the degree of the chart in the residue field is necessary. -/
theorem normal_fiber_of_splitting (R k P D K E L F : Type u)
    [CommRing R] [CommRing k] [CommRing P] [IsDomain P]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra R k] [Algebra R P]
    [Algebra R D] [Algebra P D] [IsScalarTower R P D] [Module.Finite P D]
    [IsDomain (k ⊗[R] D)] [IsIntegrallyClosed (k ⊗[R] D)]
    [Field K] [Field E] [CharZero E] [Field L] [CharZero L] [Field F]
    [Algebra P K] [IsFractionRing P K] [Algebra D E] [IsFractionRing D E]
    [Algebra P E] [Algebra K E] [IsScalarTower P K E] [IsScalarTower P D E] [FiniteDimensional K E]
    [Algebra K L] [Algebra P L] [IsScalarTower P K L]
    [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [Algebra R (integralClosure P L)] [IsScalarTower R P (integralClosure P L)]
    (hcurve : ∀ (k' : Type u) [Field k'] [IsAlgClosed k'] [Algebra R k'],
      IsDedekindDomain (D ⊗[R] k'))
    (f : D[X]) (hm : f.Monic) (hs : f.Separable)
    [IsSplittingField E F (f.map (algebraMap D E))] (φ : L →ₐ[K] F) :
    IsReduced (k ⊗[R] (integralClosure P L)) ∧ IsIntegrallyClosed (k ⊗[R] (integralClosure P L)) := by
  let A := integralClosure P L
  have : FiniteDimensional E F := IsSplittingField.finiteDimensional F (f.map (algebraMap D E))
  have : FiniteDimensional K F := Module.Finite.trans E F
  have : FiniteDimensional K L := Module.Finite.of_injective φ.toLinearMap φ.injective
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K L F := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite K L F
  let := ((algebraMap K F).comp (algebraMap P K)).toAlgebra
  let := ((algebraMap E F).comp (algebraMap D E)).toAlgebra
  let S := integralClosure P F
  have : IsScalarTower P K F := .of_algebraMap_eq' rfl
  have : IsScalarTower D E F := .of_algebraMap_eq' rfl
  have : IsScalarTower P L F := .to₁₃₄ P K L F
  have : IsScalarTower P E F := .to₁₃₄ P K E F
  have : IsScalarTower P D F := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply P E F, IsScalarTower.algebraMap_apply P D E,
      ← IsScalarTower.algebraMap_apply D E F]
  obtain ⟨hf, het⟩ := finite_etale_normalization_of_splittingField D E F F f hm hs (AlgHom.id E F)
  let d : D →ₐ[P] S := (IsScalarTower.toAlgHom P D F).codRestrict S
    fun x ↦ (Algebra.IsIntegral.isIntegral (R := P) x).map (IsScalarTower.toAlgHom P D F)
  let := d.toRingHom.toAlgebra
  have : IsScalarTower P D S := .of_algebraMap_eq fun x ↦ (d.commutes x).symm
  have : IsScalarTower D S F := .of_algebraMap_eq' rfl
  have : IsIntegralClosure S D F := IsIntegralClosure.tower_top (R := P)
  let e := IsIntegralClosure.equiv D (integralClosure D F) F S
  have : Module.Finite D S := Module.Finite.equiv e.toLinearEquiv
  have : Algebra.Etale D S := Algebra.Etale.of_equiv e
  let := ((algebraMap P S).comp (algebraMap R P)).toAlgebra
  have : IsScalarTower R P S := .of_algebraMap_eq' rfl
  have : IsScalarTower R D S := .to₁₃₄ R P D S
  let i : A →ₐ[P] S := ((IsScalarTower.toAlgHom P L F).comp A.val).codRestrict S
    fun a ↦ a.property.map (IsScalarTower.toAlgHom P L F)
  let := i.toRingHom.toAlgebra
  let := ((algebraMap L F).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L F := .of_algebraMap_eq' rfl
  have : IsScalarTower A S F := .of_algebraMap_eq' rfl
  have : IsScalarTower P A F := .to₁₂₄ P A L F
  have : IsScalarTower P A S := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : IsScalarTower R A S := .to₁₃₄ R P A S
  have : Module.Finite P S := Module.Finite.trans D S
  have : Module.Finite A S := Module.Finite.of_restrictScalars_finite P A S
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y h ↦
    Subtype.ext ((algebraMap L F).injective (congrArg Subtype.val h))
  have : IsFractionRing A L := IsIntegralClosure.isFractionRing_of_finite_extension P K L A
  have : IsIntegrallyClosed A := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : IsIntegralClosure S A F := IsIntegralClosure.tower_top (R := P) (A := A) (B := F) (C := S)
  have := faithfullyFlat_of_curve_normalization R A D S L F hcurve
  obtain ⟨_, _⟩ := normal_baseChange_of_finite_etale R k D S
  exact reduced_normal_fiber_of_faithfullyFlat R k A S
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
