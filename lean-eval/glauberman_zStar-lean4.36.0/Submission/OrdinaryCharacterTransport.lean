import Submission.GeneralizedDecompositionFormula

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance (P : Prop) : Decidable P := Classical.propDecidable P

def ordinaryCharacterValueSet
    (G : Type*) [Group G] : Set ℂ :=
  Set.range fun index : OrdinaryIrrep G × G =>
    index.1.character index.2

abbrev OrdinaryCyclotomicField
    (G : Type*) [Group G] :=
  Subfield.closure (ordinaryCharacterValueSet G)

noncomputable def ordinaryCharacterCyclotomic
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) (g : G) :
    OrdinaryCyclotomicField G :=
  ⟨χ.character g, Subfield.subset_closure ⟨(χ, g), rfl⟩⟩

abbrev OrdinaryTwoAdicField := BrauerWittAlgebraicClosure

noncomputable def ordinaryCharacterTwoAdic
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) (g : G) :
    OrdinaryTwoAdicField :=
  brauerWittAlgebraicClosureEquivComplex.symm (χ.character g)

theorem ordinaryCharacterCyclotomic_map_complex
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) (g : G) :
    (ordinaryCharacterCyclotomic χ g : ℂ) = χ.character g :=
  rfl

@[simp]
theorem ordinaryCharacterTwoAdic_map_complex
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) (g : G) :
    brauerWittAlgebraicClosureEquivComplex
      (ordinaryCharacterTwoAdic χ g) = χ.character g := by
  exact brauerWittAlgebraicClosureEquivComplex.apply_symm_apply _

theorem ordinaryCharacterTwoAdic_conj
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) (g a : G) :
    ordinaryCharacterTwoAdic χ (a * g * a⁻¹) =
      ordinaryCharacterTwoAdic χ g := by
  apply brauerWittAlgebraicClosureEquivComplex.injective
  simp only [ordinaryCharacterTwoAdic_map_complex]
  exact FDRep.char_conj χ.rep g a

theorem ordinaryCharacterTwoAdic_degree
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) :
    brauerWittAlgebraicClosureEquivComplex
      (ordinaryCharacterTwoAdic χ 1) = χ.degree :=
  ordinaryCharacterTwoAdic_map_complex χ 1

theorem ordinaryCharacterTwoAdic_orthogonality
    {G : Type*} [Group G] [Finite G]
    (χ ψ : OrdinaryIrrep G) :
    (Nat.card G : OrdinaryTwoAdicField)⁻¹ *
        ∑ g : G, ordinaryCharacterTwoAdic χ g *
          ordinaryCharacterTwoAdic ψ g⁻¹ =
      if Nonempty (χ.rep ≅ ψ.rep) then 1 else 0 := by
  classical
  letI : CategoryTheory.Simple χ.rep := OrdinaryIrrep.rep_simple χ
  letI : CategoryTheory.Simple ψ.rep := OrdinaryIrrep.rep_simple ψ
  apply brauerWittAlgebraicClosureEquivComplex.injective
  simpa [ordinaryCharacterTwoAdic, OrdinaryIrrep.character] using
    (FDRep.char_orthonormal χ.rep ψ.rep)

end
end Submission
