import Submission.PretransitiveBrauerImageFactorSum
import Submission.ConditionalFactorOrbitRemainderOrbitStabilizer

namespace Submission

noncomputable section

theorem fixedCosetStabilizer_mem_normalizer_traceSupport
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
    (h.1 : G) ∈ Subgroup.normalizer
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) := by
  let g := fixedNormalizerCosetRepresentative Q q
  let n : G := g⁻¹ * (h.1 : G) * g
  have hfixed := MulAction.mem_stabilizer_iff.mp h.2
  have hfixedVal := congrArg Subtype.val hfixed
  change (h.1 : G) • q.1 = q.1 at hfixedVal
  rw [← fixedNormalizerCosetRepresentative_mk Q q] at hfixedVal
  change ((((h.1 : G) * g : G)) :
      G ⧸ Subgroup.normalizer (Q : Set G)) =
    ((g : G) : G ⧸ Subgroup.normalizer (Q : Set G)) at hfixedVal
  have hn : n ∈ Subgroup.normalizer (Q : Set G) := by
    have hmem := QuotientGroup.eq.mp hfixedVal
    have hinv := (Subgroup.normalizer (Q : Set G)).inv_mem hmem
    simpa [n, mul_inv_rev, mul_assoc] using hinv
  have hQmap : Q.map (MulAut.conj (h.1 : G)).toMonoidHom = Q := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mp
    exact Subgroup.centralizer_le_normalizer (Q : Set G) h.1.property
  have hnmap : Q.map (MulAut.conj n).toMonoidHom = Q :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hn
  have hcomp :
      (MulAut.conj (h.1 : G)).toMonoidHom.comp
          (MulAut.conj g).toMonoidHom =
        (MulAut.conj g).toMonoidHom.comp
          (MulAut.conj n).toMonoidHom := by
    ext a
    change (h.1 : G) * (g * a * g⁻¹) * (h.1 : G)⁻¹ =
      g * (n * a * n⁻¹) * g⁻¹
    dsimp only [n]
    group
  have hQgmap :
      (Q.map (MulAut.conj g).toMonoidHom).map
          (MulAut.conj (h.1 : G)).toMonoidHom =
        Q.map (MulAut.conj g).toMonoidHom := by
    calc
      (Q.map (MulAut.conj g).toMonoidHom).map
          (MulAut.conj (h.1 : G)).toMonoidHom =
        Q.map ((MulAut.conj (h.1 : G)).toMonoidHom.comp
          (MulAut.conj g).toMonoidHom) :=
            Subgroup.map_map Q _ _
      _ = Q.map ((MulAut.conj g).toMonoidHom.comp
          (MulAut.conj n).toMonoidHom) := by rw [hcomp]
      _ = (Q.map (MulAut.conj n).toMonoidHom).map
          (MulAut.conj g).toMonoidHom :=
            (Subgroup.map_map Q _ _).symm
      _ = Q.map (MulAut.conj g).toMonoidHom := by rw [hnmap]
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,
    fixedNormalizerCosetTraceSupportTwoSubgroup, Subgroup.map_sup]
  change Q.map (MulAut.conj (h.1 : G)).toMonoidHom ⊔
      (Q.map (MulAut.conj g).toMonoidHom).map
        (MulAut.conj (h.1 : G)).toMonoidHom =
    Q ⊔ Q.map (MulAut.conj g).toMonoidHom
  rw [hQmap, hQgmap]

def fixedCosetStabilizerToTraceSupportNormalizerMonoidHom
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q →*
      Subgroup.normalizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) :=
  ((Subgroup.centralizer (Q : Set G)).subtype.comp
      (MulAction.stabilizer
        (Subgroup.centralizer (Q : Set G)) q).subtype).codRestrict
    (Subgroup.normalizer
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))
    (fixedCosetStabilizer_mem_normalizer_traceSupport Q q)

theorem traceSupportCentralizerToFixedCosetStabilizerMonoidHom_injective
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Function.Injective
      (traceSupportCentralizerToFixedCosetStabilizerMonoidHom Q q) := by
  intro a b hab
  apply Subtype.ext
  exact congrArg
    (fun h : MulAction.stabilizer
      (Subgroup.centralizer (Q : Set G)) q ↦ (h.1.1 : G)) hab

theorem traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_conjugation
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (z : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) :
    traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
        (normalizerCentralizerGroupAlgebraConjugation
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
          (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h) z) =
      groupAlgebraConjugation h
        (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q z) := by
  induction z using MonoidAlgebra.induction_on with
  | of c =>
      simp only [normalizerCentralizerGroupAlgebraConjugation_single,
        traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra,
        MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapDomain_single, groupAlgebraConjugation_apply,
        MonoidAlgebra.single_mul_single, one_mul]
      congr 1
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

theorem factorOrbitLargerCentralizerTraceTerm_stabilizer_conjugation
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
    normalizerCentralizerGroupAlgebraConjugation
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
        (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h)
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q) =
      factorOrbitLargerCentralizerTraceTerm Q hQ B x q := by
  apply (MonoidAlgebra.mapDomain_injective
    (traceSupportCentralizerToFixedCosetStabilizerMonoidHom_injective Q q))
  change traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
      (normalizerCentralizerGroupAlgebraConjugation
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
        (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h)
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)) =
    traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
      (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)
  rw [traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_conjugation,
    traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_largerTraceTerm]
  let term := factorOrbitStabilizerTraceTerm Q hQ B x q
  have hcomm := Subalgebra.mem_center_iff.mp
    (factorOrbitStabilizerTraceTerm_mem_center Q hQ B x q)
    (MonoidAlgebra.single h 1)
  change MonoidAlgebra.single h 1 * term =
    term * MonoidAlgebra.single h 1 at hcomm
  change groupAlgebraConjugation h term = term
  rw [groupAlgebraConjugation_apply, hcomm, mul_assoc,
    MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
    ← MonoidAlgebra.one_def, mul_one]

def LargerTraceTermPrimitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :=
  {y : BrauerImagePrimitiveFactor
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B //
    y.1 * factorOrbitLargerCentralizerTraceTerm Q hQ B x q = y.1}

noncomputable instance largerTraceTermPrimitiveFactorMulAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    MulAction (MulAction.stabilizer
      (Subgroup.centralizer (Q : Set G)) q)
      (LargerTraceTermPrimitiveFactor Q hQ B x q hS) where
  smul h y := ⟨
    fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h • y.1, by
      let transport := normalizerCentralizerGroupAlgebraConjugation
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
        (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h)
      let term := factorOrbitLargerCentralizerTraceTerm Q hQ B x q
      have hmapped := congrArg transport y.2
      have hterm : transport term = term :=
        factorOrbitLargerCentralizerTraceTerm_stabilizer_conjugation
          Q hQ B x q h
      change transport y.1.1 * term = transport y.1.1
      calc
        transport y.1.1 * term =
            transport y.1.1 * transport term :=
          congrArg (transport y.1.1 * ·) hterm.symm
        _ = transport (y.1.1 * term) := (map_mul transport _ _).symm
        _ = transport y.1.1 := hmapped⟩
  one_smul y := by
    apply Subtype.ext
    change (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q 1) •
        y.1 = y.1
    rw [map_one, one_smul]
  mul_smul h k y := by
    apply Subtype.ext
    change (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q (h * k)) •
        y.1 =
      (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h) •
        ((fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q k) • y.1)
    rw [map_mul, mul_smul]

@[simp]
theorem largerTraceTermPrimitiveFactor_smul_val
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    (h • y).1 =
      fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h • y.1 := rfl

end

end Submission
