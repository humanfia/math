import Mathlib
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
noncomputable section
/-- Extend an embedded field by the Galois base field inside a common ambient
extension. Its relative Galois group has order dividing that of the base cover. -/
theorem exists_galois_compositum (K E L F : Type*) [Field K] [Field E] [Field L] [Field F]
    [Algebra K E] [Algebra K L] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [FiniteDimensional K E] [IsGalois K E] [FiniteDimensional E F] (φ : L →ₐ[K] F) :
    ∃ (M : IntermediateField K F) (e : E →ₐ[K] M) (i : L →ₐ[K] M),
      M.val.comp e = IsScalarTower.toAlgHom K E F ∧ M.val.comp i = φ ∧
      letI := i.toRingHom.toAlgebra
      IsGalois L M ∧ Nat.card Gal(M/L) ∣ Module.finrank K E := by
  let ψ := IsScalarTower.toAlgHom K E F
  let M := ψ.fieldRange ⊔ φ.fieldRange
  let e : E →ₐ[K] M := ψ.codRestrict M.toSubalgebra fun z ↦ le_sup_left (b := φ.fieldRange) ⟨z, rfl⟩
  let i : L →ₐ[K] M := φ.codRestrict M.toSubalgebra fun z ↦ le_sup_right (a := ψ.fieldRange) ⟨z, rfl⟩
  refine ⟨M, e, i, rfl, rfl, ?_⟩
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have hsup : e.fieldRange ⊔ i.fieldRange = ⊤ := by
    apply IntermediateField.map_injective M.val
    rw [IntermediateField.map_sup, AlgHom.map_fieldRange, AlgHom.map_fieldRange,
      ← M.val.fieldRange_eq_map, IntermediateField.fieldRange_val]
    rfl
  have : FiniteDimensional K F := Module.Finite.trans E F
  have : FiniteDimensional K e.fieldRange := Module.Finite.equiv e.equivFieldRange.toLinearEquiv
  have : IsGalois K e.fieldRange := IsGalois.of_algEquiv e.equivFieldRange
  have : IsGalois i.fieldRange M := IsGalois.sup_right _ _ hsup
  have hcomm : (algebraMap L M).comp i.equivFieldRange.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl M).toRingHom.comp (algebraMap i.fieldRange M) := by
    apply RingHom.ext
    intro x
    exact congrArg Subtype.val (i.equivFieldRange.apply_symm_apply x)
  have : IsGalois L M := IsGalois.of_equiv_equiv (f := i.equivFieldRange.symm.toRingEquiv) (g := RingEquiv.refl M) hcomm
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  refine ⟨inferInstance, ?_⟩
  have hd := Subgroup.card_dvd_of_injective _ (IntermediateField.restrictRestrictAlgEquivMapHom_injective _ _ hsup)
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    Algebra.finrank_eq_of_equiv_equiv _ _ hcomm, ← e.equivFieldRange.toLinearEquiv.finrank_eq] at hd
  rwa [IsGalois.card_aut_eq_finrank]
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
