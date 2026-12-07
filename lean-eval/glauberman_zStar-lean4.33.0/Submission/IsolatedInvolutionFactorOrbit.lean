import Submission.IsolatedInvolutionCenterTransfer
import Submission.ModularCentralCharacterUniqueness
import Submission.ThirdMainOrbitCollapse

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def involutionCentralizerAlgEquiv
    {G : Type} [Group G] (u : G) :
    MonoidAlgebra BrauerField
        (Subgroup.centralizer (Subgroup.zpowers u : Set G)) ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField (Subgroup.centralizer ({u} : Set G)) :=
  MonoidAlgebra.domCongr BrauerField BrauerField
    (MulEquiv.subgroupCongr (centralizer_zpowers_eq_centralizer_singleton u))

theorem involutionCentralizerAlgEquiv_brauerHomomorphismCenter
    {G : Type} [Group G] [Finite G]
    (u : G) (hQ : IsPGroup 2 (Subgroup.zpowers u))
    (z : ModularGroupAlgebraCenter G) :
    involutionCentralizerAlgEquiv u
        (brauerHomomorphismCenter (Subgroup.zpowers u) hQ z).1 =
      involutionCentralizerRestriction u z.1 := by
  ext c
  simp [involutionCentralizerAlgEquiv, brauerHomomorphismCenter,
    brauerHomomorphism, modularCenterToBrauerFixed, brauerProjection,
    involutionCentralizerRestriction]

noncomputable def factorOrbitSumSingletonCenter
    {G : Type} [Group G] [Finite G]
    (u : G) (hQ : IsPGroup 2 (Subgroup.zpowers u)) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor (Subgroup.zpowers u) hQ B) :
    ModularGroupAlgebraCenter (Subgroup.centralizer ({u} : Set G)) :=
  ⟨involutionCentralizerAlgEquiv u
      (brauerImageFactorOrbitSum (Subgroup.zpowers u) hQ B x), by
    rw [Subalgebra.mem_center_iff]
    intro z
    let e := involutionCentralizerAlgEquiv u
    have hcomm := brauerImageFactorOrbitSum_central
      (Subgroup.zpowers u) hQ B x (e.symm z)
    have hmapped := congrArg e hcomm
    simpa only [map_mul, e.apply_symm_apply] using hmapped.symm⟩

noncomputable def factorOrbitSumAmbientCenter
    {G : Type} [Group G] [Finite G]
    (u : G) (hQ : IsPGroup 2 (Subgroup.zpowers u)) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor (Subgroup.zpowers u) hQ B) :
    ModularGroupAlgebraCenter G :=
  brauerConjugationTraceCenter u (factorOrbitSumSingletonCenter u hQ B x)

theorem brauerHomomorphismCenter_factorOrbitSumAmbientCenter
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hisolated : ∀ g : G,
      (g * u * g⁻¹) * u = u * (g * u * g⁻¹) → g * u * g⁻¹ = u)
    (hQ : IsPGroup 2 (Subgroup.zpowers u)) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor (Subgroup.zpowers u) hQ B) :
    brauerHomomorphismCenter (Subgroup.zpowers u) hQ
        (factorOrbitSumAmbientCenter u hQ B x) =
      brauerImageFactorOrbitSumCenter (Subgroup.zpowers u) hQ B x := by
  have huOrder : orderOf u = 2 := by
    apply orderOf_eq_prime
    · simpa only [pow_two] using hu2
    · exact hu1
  apply Subtype.ext
  apply (involutionCentralizerAlgEquiv u).injective
  rw [involutionCentralizerAlgEquiv_brauerHomomorphismCenter]
  change involutionCentralizerRestriction u
      (brauerConjugationTrace u (factorOrbitSumSingletonCenter u hQ B x)) = _
  rw [involutionCentralizerRestriction_brauerConjugationTrace u huOrder hisolated]
  rfl

theorem brauerImagePrimitiveFactor_isPretransitive_of_isolated_involution
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hisolated : ∀ g : G,
      (g * u * g⁻¹) * u = u * (g * u * g⁻¹) → g * u * g⁻¹ = u)
    (hQ : IsPGroup 2 (Subgroup.zpowers u)) (B : BrauerBlock G) :
    MulAction.IsPretransitive
      (Subgroup.normalizer (Subgroup.zpowers u : Set G))
      (BrauerImagePrimitiveFactor (Subgroup.zpowers u) hQ B) := by
  refine ⟨?_⟩
  intro x y
  let z := factorOrbitSumAmbientCenter u hQ B x
  have hbrauer : brauerHomomorphismCenter (Subgroup.zpowers u) hQ z =
      brauerImageFactorOrbitSumCenter (Subgroup.zpowers u) hQ B x :=
    brauerHomomorphismCenter_factorOrbitSumAmbientCenter
      u hu1 hu2 hisolated hQ B x
  have hxValue : inducedModularCentralCharacter (Subgroup.zpowers u) hQ
      (brauerImagePrimitiveFactorIrrep x) z = 1 := by
    change modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
      (brauerHomomorphismCenter (Subgroup.zpowers u) hQ z) = 1
    rw [hbrauer]
    apply (modularCentralCharacter_factorOrbitSum_eq_one_iff
      (Subgroup.zpowers u) hQ B x (brauerImagePrimitiveFactorIrrep x)).2
    exact ⟨x, self_mem_brauerImageFactorOrbitFinset
      (Subgroup.zpowers u) hQ B x, brauerImagePrimitiveFactorIrrep_block x⟩
  have hyValue : inducedModularCentralCharacter (Subgroup.zpowers u) hQ
      (brauerImagePrimitiveFactorIrrep y) z = 1 := by
    rw [← inducedModularCentralCharacter_factor_eq
      (Subgroup.zpowers u) hQ B x y]
    exact hxValue
  have hyOrbitValue : modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
      (brauerImageFactorOrbitSumCenter (Subgroup.zpowers u) hQ B x) = 1 := by
    change modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
      (brauerHomomorphismCenter (Subgroup.zpowers u) hQ z) = 1 at hyValue
    rwa [hbrauer] at hyValue
  obtain ⟨w, hwOrbit, hwBlock⟩ :=
    (modularCentralCharacter_factorOrbitSum_eq_one_iff
      (Subgroup.zpowers u) hQ B x (brauerImagePrimitiveFactorIrrep y)).1
      hyOrbitValue
  have hwy : w = y := by
    apply brauerImagePrimitiveFactorBlock_injective
    exact hwBlock.symm.trans (brauerImagePrimitiveFactorIrrep_block y)
  rw [hwy] at hwOrbit
  exact (mem_brauerImageFactorOrbitFinset
    (Subgroup.zpowers u) hQ B x y).1 hwOrbit

theorem thirdMain_principalBlock_centralizer_of_isolated_involution
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hisolated : ∀ g : G,
      (g * u * g⁻¹) * u = u * (g * u * g⁻¹) → g * u * g⁻¹ = u)
    (hQ : IsPGroup 2 (Subgroup.zpowers u))
    (b : BrauerBlock (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hpair : IsBrauerPair (Subgroup.zpowers u) b (principalBlock G)) :
    b = principalBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) :=
  thirdMain_principalBlock_centralizer_of_factor_pretransitive
    u hu1 hu2 hQ
      (brauerImagePrimitiveFactor_isPretransitive_of_isolated_involution
        u hu1 hu2 hisolated hQ (principalBlock G))
    b hpair

end

end Submission
