import Submission.FixedCosetStabilizerFactorAction

namespace Submission

noncomputable section

open scoped BigOperators

local instance largerTraceTermPrimitiveFactorFinsetDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem exists_largerTraceTermPrimitiveFactor_finset_sum_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    ∃ factors : Finset (LargerTraceTermPrimitiveFactor Q hQ B x q hS),
      ∑ y ∈ factors, y.1.1 =
        factorOrbitLargerCentralizerTraceTerm Q hQ B x q := by
  obtain ⟨rawFactors, hrawFactors, hrawSum⟩ :=
    exists_largerTraceTerm_primitiveFactor_finset Q hQ B x q hS
  let packageFactor : {y // y ∈ rawFactors} ↪
      LargerTraceTermPrimitiveFactor Q hQ B x q hS :=
    { toFun := fun y ↦ ⟨y.1, hrawFactors y.1 y.2⟩
      inj' := by
        intro y z hyz
        apply Subtype.ext
        exact congrArg
          (fun w : LargerTraceTermPrimitiveFactor Q hQ B x q hS ↦ w.1) hyz }
  refine ⟨rawFactors.attach.map packageFactor, ?_⟩
  rw [Finset.sum_map]
  change (∑ y ∈ rawFactors.attach,
    (y.1.1 : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))) =
    factorOrbitLargerCentralizerTraceTerm Q hQ B x q
  exact (Finset.sum_attach rawFactors (fun y ↦ y.1)).trans hrawSum

noncomputable def largerTraceTermPrimitiveFactorFinset
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    Finset (LargerTraceTermPrimitiveFactor Q hQ B x q hS) :=
  Classical.choose
    (exists_largerTraceTermPrimitiveFactor_finset_sum_eq Q hQ B x q hS)

theorem largerTraceTermPrimitiveFactorFinset_sum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    ∑ y ∈ largerTraceTermPrimitiveFactorFinset Q hQ B x q hS, y.1.1 =
      factorOrbitLargerCentralizerTraceTerm Q hQ B x q :=
  Classical.choose_spec
    (exists_largerTraceTermPrimitiveFactor_finset_sum_eq Q hQ B x q hS)

theorem mem_largerTraceTermPrimitiveFactorFinset
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    y ∈ largerTraceTermPrimitiveFactorFinset Q hQ B x q hS := by
  let factors := largerTraceTermPrimitiveFactorFinset Q hQ B x q hS
  by_contra hy
  have hproducts : (∑ z ∈ factors, z.1.1 * y.1.1) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    apply brauerImagePrimitiveFactor_mul_eq_zero_of_ne
    intro hzy
    apply hy
    have : z = y := by
      apply Subtype.ext
      exact hzy
    exact this ▸ hz
  have hmapped := congrArg
    (fun z : MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) ↦
      z * y.1.1)
    (largerTraceTermPrimitiveFactorFinset_sum Q hQ B x q hS)
  have htermY : factorOrbitLargerCentralizerTraceTerm Q hQ B x q * y.1.1 =
      y.1.1 := by
    exact (y.1.2.1.2.1
      (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)).symm.trans y.2
  change (∑ z ∈ factors, z.1.1) * y.1.1 =
      factorOrbitLargerCentralizerTraceTerm Q hQ B x q * y.1.1 at hmapped
  rw [Finset.sum_mul, hproducts, htermY] at hmapped
  exact y.1.2.1.2.2.1 hmapped.symm

noncomputable instance largerTraceTermPrimitiveFactorFintype
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    Fintype (LargerTraceTermPrimitiveFactor Q hQ B x q hS) where
  elems := largerTraceTermPrimitiveFactorFinset Q hQ B x q hS
  complete := mem_largerTraceTermPrimitiveFactorFinset Q hQ B x q hS

end

end Submission
