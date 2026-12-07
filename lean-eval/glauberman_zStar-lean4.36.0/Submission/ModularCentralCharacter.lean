import Submission.BrauerImageFactorOrbitInvariant

namespace Submission

noncomputable section

abbrev ModularGroupAlgebraCenter (G : Type*) [Group G] :=
  Subalgebra.center BrauerField (MonoidAlgebra BrauerField G)

private theorem brauerIrrep_rep_nontrivial_for_centralCharacter
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

noncomputable def modularCentralAction
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ModularGroupAlgebraCenter G →ₐ[BrauerField]
      Representation.IntertwiningMap (FDRep.ρ φ.rep) (FDRep.ρ φ.rep) where
  toFun z := Representation.IntertwiningMap.centralAlgebraMul
    (FDRep.ρ φ.rep) (by
      rw [Submonoid.mem_center_iff]
      intro a
      exact Subalgebra.mem_center_iff.mp z.2 a)
  map_one' := by ext v; simp
  map_mul' z w := by ext v; simp
  map_zero' := by ext v; simp
  map_add' z w := by ext v; simp
  commutes' r := by ext v; simp

noncomputable def brauerIrrepScalarEquiv
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    BrauerField ≃ₐ[BrauerField]
      Representation.IntertwiningMap (FDRep.ρ φ.rep) (FDRep.ρ φ.rep) := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  exact AlgEquiv.ofBijective
    (Algebra.ofId BrauerField
      (Representation.IntertwiningMap (FDRep.ρ φ.rep) (FDRep.ρ φ.rep)))
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := FDRep.ρ φ.rep))

noncomputable def modularCentralCharacter
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ModularGroupAlgebraCenter G →ₐ[BrauerField] BrauerField :=
  (brauerIrrepScalarEquiv φ).symm.toAlgHom.comp (modularCentralAction φ)

theorem modularGroupAlgebraAction_center_eq_smul_one
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (z : ModularGroupAlgebraCenter G) :
    modularGroupAlgebraAction φ z.1 =
      modularCentralCharacter φ z •
        (1 : Module.End BrauerField φ.rep) := by
  letI : Nontrivial φ.rep :=
    brauerIrrep_rep_nontrivial_for_centralCharacter φ
  have hscalar := (brauerIrrepScalarEquiv φ).apply_symm_apply
    (modularCentralAction φ z)
  have hlinear := congrArg
    (fun f : Representation.IntertwiningMap (FDRep.ρ φ.rep) (FDRep.ρ φ.rep) =>
      (f : Module.End BrauerField φ.rep)) hscalar
  change modularCentralCharacter φ z •
      (1 : Module.End BrauerField φ.rep) =
    modularGroupAlgebraAction φ z.1 at hlinear
  exact hlinear.symm

end

end Submission
