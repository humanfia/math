import Submission.ProjectedCompositionFactorOrbitSupport

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def fixedCosetStabilizerRepresentation
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    FDRep BrauerField
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :=
  FDRep.of ((FDRep.ρ φ.rep).comp
    (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q).subtype)

theorem fixedCosetStabilizerRepresentation_groupAlgebraAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (a : MonoidAlgebra BrauerField
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)) :
    modularRepresentationAction
        (fixedCosetStabilizerRepresentation Q q φ) a =
      modularSubgroupGroupAlgebraAction
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ a := by
  rfl

noncomputable def fixedCosetTraceSupportBrauerImageStabilizerCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G) :
    ModularGroupAlgebraCenter
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :=
  ⟨traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
      (fixedCosetTraceSupportBrauerImageCenter Q q hS B).1, by
    rw [Subalgebra.mem_center_iff]
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of h =>
        let image := (fixedCosetTraceSupportBrauerImageCenter Q q hS B).1
        let embedded :=
          traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q image
        have hinvariant :=
          normalizerCentralizerGroupAlgebraConjugation_brauerImage
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
            (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h) B
        have hintertwine :=
          traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_conjugation
            Q q h image
        change normalizerCentralizerGroupAlgebraConjugation
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
            (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h)
            image = image at hinvariant
        rw [hinvariant] at hintertwine
        have hmapped := congrArg
          (fun w : MonoidAlgebra BrauerField
              (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) ↦
            w * MonoidAlgebra.single h 1) hintertwine.symm
        change MonoidAlgebra.single h 1 * embedded =
          embedded * MonoidAlgebra.single h 1
        simpa only [groupAlgebraConjugation_apply, mul_assoc,
          MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
          ← MonoidAlgebra.one_def, mul_one] using hmapped
    | add a b ha hb =>
        simpa [add_mul, mul_add] using congrArg₂ (· + ·) ha hb
    | smul r a ha =>
        simpa [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using
          congrArg (r • ·) ha⟩

theorem fixedCosetStabilizer_brauerImageAction_eq_traceSupportAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularRepresentationAction (fixedCosetStabilizerRepresentation Q q φ)
        (fixedCosetTraceSupportBrauerImageStabilizerCenter Q q hS B).1 =
      modularRepresentationAction (fixedCosetTraceSupportRepresentation Q q φ)
        (fixedCosetTraceSupportBrauerImageCenter Q q hS B).1 := by
  rw [fixedCosetStabilizerRepresentation_groupAlgebraAction]
  exact modularSubgroupGroupAlgebraAction_traceSupportEmbedding Q q φ
    (fixedCosetTraceSupportBrauerImageCenter Q q hS B).1

theorem fixedCosetStabilizer_brauerImageRange_eq_traceSupportRange
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    (modularCentralActionRange
      (fixedCosetStabilizerRepresentation Q q φ)
      (fixedCosetTraceSupportBrauerImageStabilizerCenter Q q hS B)).toSubmodule =
    (modularCentralActionRange
      (fixedCosetTraceSupportRepresentation Q q φ)
      (fixedCosetTraceSupportBrauerImageCenter Q q hS B)).toSubmodule := by
  exact congrArg LinearMap.range
    (fixedCosetStabilizer_brauerImageAction_eq_traceSupportAction
      Q q hS B φ)

noncomputable def fixedCosetStabilizerImageRepresentation
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    FDRep BrauerField
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :=
  brauerSubrepresentation (fixedCosetStabilizerRepresentation Q q φ)
    (modularCentralActionRange
      (fixedCosetStabilizerRepresentation Q q φ)
      (fixedCosetTraceSupportBrauerImageStabilizerCenter Q q hS B))

noncomputable def fixedCosetStabilizerImageRangeEquiv
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    fixedCosetStabilizerImageRepresentation Q q hS B φ ≃ₗ[BrauerField]
      fixedCosetTraceSupportImageRepresentation Q q hS B φ :=
  LinearEquiv.ofEq
    (modularCentralActionRange
      (fixedCosetStabilizerRepresentation Q q φ)
      (fixedCosetTraceSupportBrauerImageStabilizerCenter Q q hS B)).toSubmodule
    (modularCentralActionRange
      (fixedCosetTraceSupportRepresentation Q q φ)
      (fixedCosetTraceSupportBrauerImageCenter Q q hS B)).toSubmodule
    (fixedCosetStabilizer_brauerImageRange_eq_traceSupportRange
      Q q hS B φ)

theorem fixedCosetStabilizerImageRangeEquiv_rho
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (c : Subgroup.centralizer
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))
    (v : fixedCosetStabilizerImageRepresentation Q q hS B φ) :
    fixedCosetStabilizerImageRangeEquiv Q q hS B φ
        (FDRep.ρ (fixedCosetStabilizerImageRepresentation Q q hS B φ)
          (traceSupportCentralizerToFixedCosetStabilizerMonoidHom Q q c) v) =
      FDRep.ρ (fixedCosetTraceSupportImageRepresentation Q q hS B φ) c
        (fixedCosetStabilizerImageRangeEquiv Q q hS B φ v) := by
  apply Subtype.ext
  rfl

end

end Submission
