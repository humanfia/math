import Submission.Obl.Mazur__normalized_finite_j_open_smooth.Compositum
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.GaloisNormalization
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.NormalFibers
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.SeparableCover
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Polynomial
open scoped TensorProduct
noncomputable section
/-- Suppose a parameter ring P has a normal integral cover D, generically Galois
of invertible degree. If the target field embeds in the splitting field of a
monic separable equation over D, its P-normalization has reduced normal fibers
wherever D has normal domain fibers. -/
theorem normal_fiber_of_tame_splitting (R k P D K E L F : Type*)
    [CommRing R] [CommRing k] [CommRing P] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra R k] [Algebra R P] [Algebra R D] [Algebra P D] [IsScalarTower R P D]
    [Algebra.IsIntegral P D] [IsDomain (k ⊗[R] D)] [IsIntegrallyClosed (k ⊗[R] D)]
    [Field K] [Field E] [CharZero E] [Field L] [Field F]
    [Algebra P K] [Algebra D E] [IsFractionRing D E] [Algebra P E] [Algebra K E]
    [IsScalarTower P K E] [IsScalarTower P D E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K L] [Algebra P L] [IsScalarTower P K L]
    [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [Algebra R (integralClosure P L)] [IsScalarTower R P (integralClosure P L)]
    (hdeg : IsUnit (Module.finrank K E : R)) (f : D[X]) (hm : f.Monic) (hs : f.Separable)
    [IsSplittingField E F (f.map (algebraMap D E))] (φ : L →ₐ[K] F) :
    IsReduced (k ⊗[R] (integralClosure P L)) ∧ IsIntegrallyClosed (k ⊗[R] (integralClosure P L)) := by
  have : FiniteDimensional E F := IsSplittingField.finiteDimensional F (f.map (algebraMap D E))
  have : FiniteDimensional K F := Module.Finite.trans E F
  obtain ⟨M, e, i, he, _, hg, hd⟩ := exists_galois_compositum K E L F φ
  let := i.toRingHom.toAlgebra
  let := e.toRingHom.toAlgebra
  let := ((algebraMap K M).comp (algebraMap P K)).toAlgebra
  let := ((algebraMap E M).comp (algebraMap D E)).toAlgebra
  have : IsScalarTower P K M := .of_algebraMap_eq' rfl
  have : IsScalarTower D E M := .of_algebraMap_eq' rfl
  have : IsScalarTower K L M := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : IsScalarTower K E M := .of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have : IsScalarTower P L M := .to₁₃₄ P K L M
  have : IsScalarTower P E M := .to₁₃₄ P K E M
  have : IsScalarTower P D M := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply P E M, IsScalarTower.algebraMap_apply P D E,
      ← IsScalarTower.algebraMap_apply D E M]
  let v : M →ₐ[E] F := { M.val.toRingHom with commutes' := DFunLike.congr_fun he }
  have : FiniteDimensional E M := Module.Finite.of_injective v.toLinearMap v.injective
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  let := ((algebraMap E F).comp (algebraMap D E)).toAlgebra
  have : IsScalarTower D E F := .of_algebraMap_eq' rfl
  obtain ⟨hf, het⟩ := finite_etale_normalization_of_splittingField D E F M f hm hs v
  let A := integralClosure P M
  let d : D →ₐ[P] A := (IsScalarTower.toAlgHom P D M).codRestrict A
    fun x ↦ (Algebra.IsIntegral.isIntegral (R := P) x).map (IsScalarTower.toAlgHom P D M)
  let := d.toRingHom.toAlgebra
  have : IsScalarTower P D A := .of_algebraMap_eq fun x ↦ (d.commutes x).symm
  have : IsScalarTower D A M := .of_algebraMap_eq' rfl
  have : IsIntegralClosure A D M := IsIntegralClosure.tower_top (R := P)
  let eqv := IsIntegralClosure.equiv D (integralClosure D M) M A
  have : Module.Finite D A := Module.Finite.equiv eqv.toLinearEquiv
  have : Algebra.Etale D A := Algebra.Etale.of_equiv eqv
  let := ((algebraMap P A).comp (algebraMap R P)).toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' rfl
  have : IsScalarTower R D A := .to₁₃₄ R P D A
  obtain ⟨h₁, h₂⟩ := normal_baseChange_of_finite_etale R k D A
  exact reduced_normal_of_tame_normalization P L M R k
    (isUnit_of_dvd_unit (map_dvd (Nat.castRingHom R) hd) hdeg)
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
