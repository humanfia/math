/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ClassFieldTheory/Witness.lean` and `UniversalProperty.lean`.
-/

import Submission.Tower.MaxUnramifiedProPGaloisGroupExtras
import Mathlib.Topology.Order
import Mathlib.FieldTheory.KrullTopology

set_option linter.style.haveILetI false

namespace Submission.Tower

open NumberField

/-- Every finite everywhere-unramified Galois `p`-extension occurs as a
continuous quotient of the maximal unramified pro-`p` Galois group. -/
theorem MaxUnramifiedProPGaloisGroup.quotient_of_unramified_p_extension
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] [FiniteDimensional F M]
    (hunr : IsEverywhereUnramified F M)
    (hp : IsPGroup p (M ≃ₐ[F] M)) :
    ∃ φ : MaxUnramifiedProPGaloisGroup F p →* (M ≃ₐ[F] M),
      Function.Surjective φ ∧ Continuous φ := by
  classical
  let f : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let N : IntermediateField F (AlgebraicClosure F) :=
    (⊤ : IntermediateField F M).map f
  let e : M ≃ₐ[F] N :=
    (IntermediateField.topEquiv (F := F) (E := M)).symm.trans
      (IntermediateField.equivMap (L := (⊤ : IntermediateField F M)) f)
  letI : FiniteDimensional F N := e.toLinearEquiv.finiteDimensional
  letI : NumberField N := NumberField.of_module_finite F N
  letI : IsGalois F N := IsGalois.of_algEquiv e
  have hNunr : IsEverywhereUnramified F N :=
    IsEverywhereUnramified.transport e hunr
  have hNp : IsPGroup p (N ≃ₐ[F] N) :=
    IsPGroup.of_equiv hp (AlgEquiv.autCongr e)
  have hNle : N ≤ maximalUnramifiedProPF F p := by
    unfold maximalUnramifiedProPF
    exact le_iSup_of_le N <|
      le_iSup_of_le (inferInstance : FiniteDimensional F N) <|
      le_iSup_of_le (inferInstance : IsGalois F N) <|
      le_iSup_of_le hNp <|
      le_iSup_of_le (inferInstance : NumberField N) <|
      le_iSup_of_le hNunr le_rfl
  let N' : IntermediateField F (maximalUnramifiedProPF F p) :=
    IntermediateField.restrict hNle
  let eN : N' ≃ₐ[F] N :=
    (IntermediateField.liftAlgEquiv (F := N')).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict hNle))
  let e' : M ≃ₐ[F] N' := e.trans eN.symm
  letI : FiniteDimensional F N' := e'.toLinearEquiv.finiteDimensional
  letI : NumberField N' := NumberField.of_module_finite F N'
  letI : IsGalois F N' := IsGalois.of_algEquiv e'
  letI : IsGalois F (maximalUnramifiedProPF F p) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F p
  let ψ : MaxUnramifiedProPGaloisGroup F p →* (N' ≃ₐ[F] N') :=
    AlgEquiv.restrictNormalHom N'
  let φ : MaxUnramifiedProPGaloisGroup F p →* (M ≃ₐ[F] M) :=
    (AlgEquiv.autCongr e'.symm).toMonoidHom.comp ψ
  refine ⟨φ, ?_, ?_⟩
  · simpa [φ, ψ] using
      (AlgEquiv.autCongr e'.symm).surjective.comp
        (AlgEquiv.restrictNormalHom_surjective
          (F := F) (K₁ := N') (E := maximalUnramifiedProPF F p))
  · letI : TopologicalSpace (N' ≃ₐ[F] N') := krullTopology F N'
    letI : DiscreteTopology (N' ≃ₐ[F] N') :=
      krullTopology_discreteTopology_of_finiteDimensional F N'
    have hconj : Continuous
        (AlgEquiv.autCongr e'.symm : (N' ≃ₐ[F] N') → (M ≃ₐ[F] M)) :=
      continuous_of_discreteTopology
    have hψ : Continuous
        (AlgEquiv.restrictNormalHom
          (F := F) (K₁ := maximalUnramifiedProPF F p) N') :=
      InfiniteGalois.restrictNormalHom_continuous
        (k := F) (K := maximalUnramifiedProPF F p) N'
    simpa [φ, ψ] using hconj.comp hψ

end Submission.Tower
