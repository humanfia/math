import Mathlib
import Submission.BrauerInduction

namespace Submission

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

noncomputable def brauerCharacterBasis
    (G : Type*) [Group G] [Finite G] :
    Module.Basis (BrauerIrrep G) ℂ (BrauerClassFunctions G) :=
  Module.Basis.mk (brauerIrrep_linearIndependent G) (by
    rw [brauerIrrep_span_eq_top])

noncomputable def ordinarySectionClassFunction
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G) :
    BrauerClassFunctions
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) :=
  ⟨fun v ↦ χ.character (u * (v : G)), by
    intro a v
    have hau : (a : G) * u = u * a := by
      exact ((Subgroup.mem_centralizer_iff.mp a.property) u
        (Subgroup.mem_zpowers u)).symm
    change χ.rep.character (u * ((a : G) * (v : G) * (a : G)⁻¹)) =
      χ.rep.character (u * (v : G))
    rw [show u * ((a : G) * (v : G) * (a : G)⁻¹) =
        (a : G) * (u * (v : G)) * (a : G)⁻¹ by
      calc
        u * ((a : G) * (v : G) * (a : G)⁻¹) =
            (u * (a : G)) * (v : G) * (a : G)⁻¹ := by group
        _ = ((a : G) * u) * (v : G) * (a : G)⁻¹ := by rw [← hau]
        _ = (a : G) * (u * (v : G)) * (a : G)⁻¹ := by group]
    exact FDRep.char_conj χ.rep (u * (v : G)) (a : G)⟩

noncomputable def generalizedDecompositionNumber
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G))) : ℂ :=
  (brauerCharacterBasis
    (Subgroup.centralizer (Subgroup.zpowers u : Set G))).repr
    (ordinarySectionClassFunction χ u) φ

theorem generalizedDecomposition_expansion
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G) :
    ordinarySectionClassFunction χ u =
      ∑ φ, generalizedDecompositionNumber χ u φ •
        (⟨φ.character, brauerCharacter_conj φ.rep⟩ :
          BrauerClassFunctions
            (Subgroup.centralizer (Subgroup.zpowers u : Set G))) := by
  symm
  simpa [generalizedDecompositionNumber, brauerCharacterBasis,
    brauerIrrepClassFunction] using
    (Module.Basis.sum_repr
      (brauerCharacterBasis
        (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
      (ordinarySectionClassFunction χ u))

theorem generalizedDecomposition_unique
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (c : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) → ℂ)
    (hc : ordinarySectionClassFunction χ u =
      ∑ φ, c φ •
        (⟨φ.character, brauerCharacter_conj φ.rep⟩ :
          BrauerClassFunctions
            (Subgroup.centralizer (Subgroup.zpowers u : Set G)))) :
    c = generalizedDecompositionNumber χ u := by
  let b := brauerCharacterBasis
    (Subgroup.centralizer (Subgroup.zpowers u : Set G))
  have hb (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G))) :
      b φ =
        (⟨φ.character, brauerCharacter_conj φ.rep⟩ :
          BrauerClassFunctions
            (Subgroup.centralizer (Subgroup.zpowers u : Set G))) := by
    simp [b, brauerCharacterBasis, brauerIrrepClassFunction,
      Module.Basis.mk_apply]
  simp_rw [← hb] at hc
  funext φ
  calc
    c φ = b.repr (∑ ψ, c ψ • b ψ) φ := by
      rw [Module.Basis.repr_sum_self]
    _ = b.repr (ordinarySectionClassFunction χ u) φ := by rw [← hc]
    _ = generalizedDecompositionNumber χ u φ := rfl

noncomputable def ordinaryTwoRegularClassFunction
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) : BrauerClassFunctions G :=
  ⟨fun g ↦ χ.character (g : G), by
    intro a g
    exact FDRep.char_conj χ.rep (g : G) a⟩

noncomputable def decompositionNumberAtOne
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) : ℂ :=
  (brauerCharacterBasis G).repr (ordinaryTwoRegularClassFunction χ) φ

abbrev BlockVertex (G : Type*) [Group G] :=
  OrdinaryIrrep G ⊕ BrauerIrrep G

def BlockAdjacent
    {G : Type*} [Group G] [Finite G] :
    BlockVertex G → BlockVertex G → Prop
  | Sum.inl χ, Sum.inr φ => decompositionNumberAtOne χ φ ≠ 0
  | Sum.inr φ, Sum.inl χ => decompositionNumberAtOne χ φ ≠ 0
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

def BlockRelated
    {G : Type*} [Group G] [Finite G] :
    BlockVertex G → BlockVertex G → Prop :=
  Relation.EqvGen BlockAdjacent

instance blockRelated_setoid
    (G : Type*) [Group G] [Finite G] : Setoid (BlockVertex G) where
  r := BlockRelated
  iseqv := ⟨Relation.EqvGen.refl,
    fun {x y} h ↦ Relation.EqvGen.symm x y h,
    fun {x y z} hxy hyz ↦ Relation.EqvGen.trans x y z hxy hyz⟩

abbrev BrauerBlock
    (G : Type*) [Group G] [Finite G] :=
  Quotient (blockRelated_setoid G)

end Submission
