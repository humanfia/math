import Submission.ModularSubrepresentationTrace
import Submission.ModularCentralCharacter

namespace Submission

open CategoryTheory

noncomputable section

local instance modularCompositionTraceSimpleDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem brauerCompositionMultiplicity_add_subrepresentation_quotient
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V))
    (φ : BrauerIrrep G) :
    brauerCompositionMultiplicity V φ =
      brauerCompositionMultiplicity (brauerSubrepresentation V W) φ +
        brauerCompositionMultiplicity (brauerQuotientRepresentation V W) φ := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add]
  change (brauerCompositionMultiplicity V φ : ℂ) =
    (brauerCompositionMultiplicity (brauerSubrepresentation V W) φ : ℂ) +
      (brauerCompositionMultiplicity (brauerQuotientRepresentation V W) φ : ℂ)
  rw [← brauerCharacterBasis_repr_eq_compositionMultiplicity,
    ← brauerCharacterBasis_repr_eq_compositionMultiplicity,
    ← brauerCharacterBasis_repr_eq_compositionMultiplicity]
  have hcharacter : brauerClassFunctionOfRep V =
      brauerClassFunctionOfRep (brauerSubrepresentation V W) +
        brauerClassFunctionOfRep (brauerQuotientRepresentation V W) := by
    apply Subtype.ext
    funext g
    exact brauerCharacter_subrepresentation_add_quotient V W g
  rw [hcharacter, map_add, Finsupp.add_apply]

noncomputable def simpleBrauerIrrep
    {G : Type} [Group G] (V : FDRep BrauerField G) [Simple V] :
    BrauerIrrep G :=
  IrrepIndex.mk (⟨V, inferInstance⟩ : SimpleFDRep BrauerField G)

noncomputable def simpleBrauerIrrepRepIso
    {G : Type} [Group G] (V : FDRep BrauerField G) [Simple V] :
    (simpleBrauerIrrep V).rep ≅ V :=
  (IrrepIndex.rep_mk_iso
    (⟨V, inferInstance⟩ : SimpleFDRep BrauerField G)).some

theorem brauerCompositionMultiplicity_simple
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) [Simple V] (φ : BrauerIrrep G) :
    brauerCompositionMultiplicity V φ =
      if φ = simpleBrauerIrrep V then 1 else 0 := by
  have hcharacter : brauerClassFunctionOfRep V =
      brauerIrrepClassFunction (simpleBrauerIrrep V) := by
    apply Subtype.ext
    exact brauerCharacter_iso (simpleBrauerIrrepRepIso V) |>.symm
  apply Nat.cast_injective (R := ℂ)
  rw [← brauerCharacterBasis_repr_eq_compositionMultiplicity, hcharacter]
  rw [show brauerIrrepClassFunction (simpleBrauerIrrep V) =
      brauerCharacterBasis G (simpleBrauerIrrep V) by
    simp [brauerCharacterBasis]]
  rw [(brauerCharacterBasis G).repr_self]
  by_cases h : φ = simpleBrauerIrrep V
  · rw [if_pos h]
    subst φ
    simp
  · rw [if_neg h]
    simp [h]

theorem trace_modularGroupAlgebraAction_center
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (z : ModularGroupAlgebraCenter G) :
    LinearMap.trace BrauerField φ.rep (modularGroupAlgebraAction φ z.1) =
      modularCentralCharacter φ z *
        (Module.finrank BrauerField φ.rep : BrauerField) := by
  rw [modularGroupAlgebraAction_center_eq_smul_one]
  rw [map_smul, LinearMap.trace_one, smul_eq_mul]

theorem trace_modularRepresentationAction_center_of_simple
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) [Simple V]
    (z : ModularGroupAlgebraCenter G) :
    LinearMap.trace BrauerField V (modularRepresentationAction V z.1) =
      modularCentralCharacter (simpleBrauerIrrep V) z *
        (Module.finrank BrauerField V : BrauerField) := by
  let ψ := simpleBrauerIrrep V
  let i : ψ.rep ≅ V := simpleBrauerIrrepRepIso V
  have haction := modularRepresentationAction_iso_conj i z.1
  have hfinrank : Module.finrank BrauerField ψ.rep =
      Module.finrank BrauerField V :=
    (FDRep.isoToLinearEquiv i).finrank_eq
  calc
    LinearMap.trace BrauerField V (modularRepresentationAction V z.1) =
        LinearMap.trace BrauerField V
          ((FDRep.isoToLinearEquiv i).conj
            (modularRepresentationAction ψ.rep z.1)) := by rw [haction]
    _ = LinearMap.trace BrauerField ψ.rep
          (modularRepresentationAction ψ.rep z.1) :=
      LinearMap.trace_conj' _ (FDRep.isoToLinearEquiv i)
    _ = modularCentralCharacter ψ z *
          (Module.finrank BrauerField ψ.rep : BrauerField) :=
      trace_modularGroupAlgebraAction_center ψ z
    _ = modularCentralCharacter ψ z *
          (Module.finrank BrauerField V : BrauerField) := by rw [hfinrank]

end

end Submission
