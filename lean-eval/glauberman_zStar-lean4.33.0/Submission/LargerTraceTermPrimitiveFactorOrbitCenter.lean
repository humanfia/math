import Submission.LargerTraceTermPrimitiveFactorOrbits

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance largerTraceTermPrimitiveFactorOrbitCenterDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem largerTraceTermPrimitiveFactorOrbitSum_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    IsIdempotentElem
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) := by
  let fiber := {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
    Quotient.mk'' y = o}
  change IsIdempotentElem (∑ y : fiber, y.1.1.1)
  let factors : Finset fiber := Finset.univ
  change IsIdempotentElem (∑ y ∈ factors, y.1.1.1)
  induction factors using Finset.induction_on with
  | empty => simp [IsIdempotentElem]
  | @insert y factors hy ih =>
      have hyRight : y.1.1.1 * (∑ z ∈ factors, z.1.1.1) = 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro z hz
        apply brauerImagePrimitiveFactor_mul_eq_zero_of_ne
        intro hyz
        apply hy
        have : y = z := by
          apply Subtype.ext
          apply Subtype.ext
          exact hyz
        exact this ▸ hz
      have hyLeft : (∑ z ∈ factors, z.1.1.1) * y.1.1.1 = 0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro z hz
        apply brauerImagePrimitiveFactor_mul_eq_zero_of_ne
        intro hzy
        apply hy
        have : z = y := by
          apply Subtype.ext
          apply Subtype.ext
          exact hzy
        exact this ▸ hz
      rw [Finset.sum_insert hy]
      change (y.1.1.1 + ∑ z ∈ factors, z.1.1.1) *
          (y.1.1.1 + ∑ z ∈ factors, z.1.1.1) =
        y.1.1.1 + ∑ z ∈ factors, z.1.1.1
      noncomm_ring [y.1.1.2.1.1.eq, ih.eq, hyRight, hyLeft]

theorem largerTraceTermPrimitiveFactorOrbitSum_mul_largerTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o *
        factorOrbitLargerCentralizerTraceTerm Q hQ B x q =
      largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o := by
  rw [largerTraceTermPrimitiveFactorOrbitSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  exact y.1.2

theorem largerTraceTermPrimitiveFactorOrbitSum_central
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    ∀ z, largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o * z =
      z * largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o := by
  intro z
  rw [largerTraceTermPrimitiveFactorOrbitSum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact y.1.1.2.1.2.1 z

noncomputable def largerTraceTermPrimitiveFactorOrbitSmulEquiv
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
    {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS // Quotient.mk'' y = o} ≃
      {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' y = o} where
  toFun y := ⟨h • y.1, by
    have hrel : MulAction.orbitRel
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (LargerTraceTermPrimitiveFactor Q hQ B x q hS) y.1 (h • y.1) :=
      MulAction.orbitRel_apply.mpr ⟨h⁻¹, by simp⟩
    exact (Quotient.sound' hrel).symm.trans y.2⟩
  invFun y := ⟨h⁻¹ • y.1, by
    have hrel : MulAction.orbitRel
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (LargerTraceTermPrimitiveFactor Q hQ B x q hS) y.1 (h⁻¹ • y.1) :=
      MulAction.orbitRel_apply.mpr ⟨h, by simp⟩
    exact (Quotient.sound' hrel).symm.trans y.2⟩
  left_inv y := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

theorem largerTraceTermPrimitiveFactorOrbitSum_stabilizer_conjugation
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
    normalizerCentralizerGroupAlgebraConjugation
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
        (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h)
        (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) =
      largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o := by
  rw [largerTraceTermPrimitiveFactorOrbitSum, map_sum]
  change (∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' y = o}, (h • y.1).1.1) =
    ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' y = o}, y.1.1.1
  exact Equiv.sum_comp
    (largerTraceTermPrimitiveFactorOrbitSmulEquiv Q hQ B x q hS o h)
    (fun y ↦ y.1.1.1)

noncomputable def largerTraceTermPrimitiveFactorOrbitStabilizerCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    ModularGroupAlgebraCenter
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :=
  ⟨traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o), by
    rw [Subalgebra.mem_center_iff]
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of h =>
        let orbitSum := largerTraceTermPrimitiveFactorOrbitSum
          Q hQ B x q hS o
        let embedded := traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra
          Q q orbitSum
        have hinvariant :=
          largerTraceTermPrimitiveFactorOrbitSum_stabilizer_conjugation
            Q hQ B x q hS o h
        have hintertwine :=
          traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_conjugation
            Q q h orbitSum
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

theorem largerTraceTermPrimitiveFactorOrbitStabilizerCenter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    IsIdempotentElem
      (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
        Q hQ B x q hS o).1 :=
  (largerTraceTermPrimitiveFactorOrbitSum_isIdempotent Q hQ B x q hS o).map
    (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q)

end

end Submission
