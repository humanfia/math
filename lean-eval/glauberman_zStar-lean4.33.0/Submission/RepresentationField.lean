import Submission.StableLattice

namespace Submission

attribute [local instance] Fintype.ofFinite

universe uK uA uG uV

noncomputable def representationMatrixCoefficient
    {A G V ι : Type*} [Field A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V)
    (index : G × ι × ι) : A := by
  classical
  exact LinearMap.toMatrix basis basis (ρ index.1).toLinearMap
    index.2.1 index.2.2

noncomputable def representationField
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) :
    IntermediateField K A :=
  IntermediateField.adjoin K
    (Set.range (representationMatrixCoefficient ρ basis))

theorem representationMatrixCoefficient_mem_field
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V)
    (index : G × ι × ι) :
    representationMatrixCoefficient ρ basis index ∈
      representationField (K := K) ρ basis := by
  apply IntermediateField.subset_adjoin K
  exact ⟨index, rfl⟩

theorem representationField_finiteDimensional
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Algebra.IsAlgebraic K A] [Group G] [Finite G]
    [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) :
    FiniteDimensional K (representationField (K := K) ρ basis) := by
  letI : Algebra.IsIntegral K A := Algebra.IsAlgebraic.isIntegral
  apply IntermediateField.finiteDimensional_adjoin
  intro coefficient _
  exact Algebra.IsIntegral.isIntegral coefficient

theorem exists_finiteDimensional_representationField
    {K : Type uK} {A : Type uA} {G : Type uG} {V : Type uV}
    [Field K] [Field A] [Algebra K A]
    [Algebra.IsAlgebraic K A] [Group G] [Finite G]
    [AddCommGroup V] [Module A V] [Module.Finite A V] :
    ∀ ρ : G →* (V ≃ₗ[A] V),
      ∃ (ι : Type uV) (_ : Finite ι) (basis : Module.Basis ι A V),
        FiniteDimensional K (representationField (K := K) ρ basis) ∧
          ∀ index : G × ι × ι,
            representationMatrixCoefficient ρ basis index ∈
              representationField (K := K) ρ basis := by
  intro ρ
  let basis := Module.Free.chooseBasis A V
  letI : Finite (Module.Free.ChooseBasisIndex A V) :=
    Module.Finite.finite_basis basis
  exact ⟨Module.Free.ChooseBasisIndex A V, inferInstance, basis,
    representationField_finiteDimensional (K := K) ρ basis,
    representationMatrixCoefficient_mem_field (K := K) ρ basis⟩

end Submission
