import Submission.FixedCosetExternalBrauer
import Submission.ConditionalFactorOrbitRemainderCenter

namespace Submission

noncomputable section

noncomputable def fixedNormalizerCosetCentralizerConjugationEquiv
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Subgroup.centralizer (Q : Set G) ≃*
      Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G) where
  toFun c := ⟨fixedNormalizerCosetRepresentative Q q * (c : G) *
      (fixedNormalizerCosetRepresentative Q q)⁻¹, by
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hcomm := Subgroup.mem_centralizer_iff.mp c.property b hb
    calc
      (fixedNormalizerCosetRepresentative Q q * b *
            (fixedNormalizerCosetRepresentative Q q)⁻¹) *
          (fixedNormalizerCosetRepresentative Q q * (c : G) *
            (fixedNormalizerCosetRepresentative Q q)⁻¹) =
        fixedNormalizerCosetRepresentative Q q * (b * (c : G)) *
          (fixedNormalizerCosetRepresentative Q q)⁻¹ := by group
      _ = fixedNormalizerCosetRepresentative Q q * ((c : G) * b) *
          (fixedNormalizerCosetRepresentative Q q)⁻¹ := by rw [hcomm]
      _ = (fixedNormalizerCosetRepresentative Q q * (c : G) *
            (fixedNormalizerCosetRepresentative Q q)⁻¹) *
          (fixedNormalizerCosetRepresentative Q q * b *
            (fixedNormalizerCosetRepresentative Q q)⁻¹) := by group⟩
  invFun c := ⟨(fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G) *
      fixedNormalizerCosetRepresentative Q q, by
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have hconjugate : fixedNormalizerCosetRepresentative Q q * a *
        (fixedNormalizerCosetRepresentative Q q)⁻¹ ∈
      fixedNormalizerCosetConjugateSubgroup Q q :=
      ⟨a, ha, rfl⟩
    have hcomm := Subgroup.mem_centralizer_iff.mp c.property _ hconjugate
    calc
      a * ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G) *
            fixedNormalizerCosetRepresentative Q q) =
        (fixedNormalizerCosetRepresentative Q q)⁻¹ *
          ((fixedNormalizerCosetRepresentative Q q * a *
            (fixedNormalizerCosetRepresentative Q q)⁻¹) * (c : G)) *
          fixedNormalizerCosetRepresentative Q q := by group
      _ = (fixedNormalizerCosetRepresentative Q q)⁻¹ *
          ((c : G) * (fixedNormalizerCosetRepresentative Q q * a *
            (fixedNormalizerCosetRepresentative Q q)⁻¹)) *
          fixedNormalizerCosetRepresentative Q q := by rw [hcomm]
      _ = ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G) *
            fixedNormalizerCosetRepresentative Q q) * a := by group⟩
  left_inv c := by ext; group
  right_inv c := by ext; group
  map_mul' a b := by
    apply Subtype.ext
    change fixedNormalizerCosetRepresentative Q q * ((a : G) * (b : G)) *
        (fixedNormalizerCosetRepresentative Q q)⁻¹ =
      (fixedNormalizerCosetRepresentative Q q * (a : G) *
          (fixedNormalizerCosetRepresentative Q q)⁻¹) *
        (fixedNormalizerCosetRepresentative Q q * (b : G) *
          (fixedNormalizerCosetRepresentative Q q)⁻¹)
    group

noncomputable def fixedNormalizerCosetCentralizerGroupAlgebraConjugation
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) :=
  MonoidAlgebra.domCongr BrauerField BrauerField
    (fixedNormalizerCosetCentralizerConjugationEquiv Q q)

noncomputable def fixedNormalizerCosetInverseConjugateNormalizer
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) (p : Q) :
    Subgroup.normalizer (Q : Set G) :=
  ⟨(fixedNormalizerCosetRepresentative Q q)⁻¹ * (p : G) *
    fixedNormalizerCosetRepresentative Q q,
    fixedNormalizerCoset_inverseConjugate_le_normalizer Q q
      ⟨p, p.property, by simp⟩⟩

noncomputable def fixedNormalizerCosetConjugatedFactorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) :=
  fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q
    (brauerImageFactorOrbitSum Q hQ B x)

theorem fixedNormalizerCosetConjugatedFactorOrbitSum_action
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) (p : Q) :
    letI := fixedNormalizerCosetConjugateCentralizerAction Q q
    actionGroupAlgebraAutomorphism Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) p
        (fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q) =
      fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q := by
  letI := fixedNormalizerCosetConjugateCentralizerAction Q q
  let n := fixedNormalizerCosetInverseConjugateNormalizer Q q p
  have hinvariant :=
    normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
      Q hQ B n x
  have htransport :
      (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm
          (actionGroupAlgebraAutomorphism Q
            (Subgroup.centralizer
              (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) p
            (fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q)) =
        normalizerCentralizerGroupAlgebraConjugation Q n
          (brauerImageFactorOrbitSum Q hQ B x) := by
    change (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm
        (actionGroupAlgebraAutomorphism Q
          (Subgroup.centralizer
            (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) p
          (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q
            (brauerImageFactorOrbitSum Q hQ B x))) =
      normalizerCentralizerGroupAlgebraConjugation Q n
        (brauerImageFactorOrbitSum Q hQ B x)
    induction brauerImageFactorOrbitSum Q hQ B x using
        MonoidAlgebra.induction_on with
    | of c =>
        simp [fixedNormalizerCosetCentralizerGroupAlgebraConjugation,
          actionGroupAlgebraAutomorphism,
          normalizerCentralizerGroupAlgebraConjugation,
          MonoidAlgebra.domCongr_single]
        congr 1
        apply Subtype.ext
        change (fixedNormalizerCosetRepresentative Q q)⁻¹ *
            ((p : G) *
              (fixedNormalizerCosetRepresentative Q q * (c : G) *
                (fixedNormalizerCosetRepresentative Q q)⁻¹) * (p : G)⁻¹) *
            fixedNormalizerCosetRepresentative Q q =
          ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (p : G) *
              fixedNormalizerCosetRepresentative Q q) * (c : G) *
            ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (p : G) *
              fixedNormalizerCosetRepresentative Q q)⁻¹
        group
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [map_smul, ha]
  apply (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm.injective
  rw [htransport, hinvariant]
  exact (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q).symm_apply_apply _ |>.symm

noncomputable abbrev fixedNormalizerCosetActionFixedGroupAlgebra
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Subalgebra BrauerField
      (MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G))) :=
  @actionFixedGroupAlgebra Q
    (Subgroup.centralizer
      (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
    inferInstance inferInstance
    (fixedNormalizerCosetConjugateCentralizerAction Q q)

noncomputable def fixedNormalizerCosetConjugatedFactorOrbitFixed
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    fixedNormalizerCosetActionFixedGroupAlgebra Q q :=
  ⟨fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q, by
    change fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q ∈
      @actionFixedGroupAlgebra Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
        inferInstance inferInstance
        (fixedNormalizerCosetConjugateCentralizerAction Q q)
    rw [mem_actionFixedGroupAlgebra]
    intro p
    exact fixedNormalizerCosetConjugatedFactorOrbitSum_action Q hQ B x q p⟩

noncomputable def fixedNormalizerCosetExternalBrauerHomomorphism
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    fixedNormalizerCosetActionFixedGroupAlgebra Q q →ₐ[BrauerField]
      MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  (fixedNormalizerCosetActionFixedGroupAlgebraEquiv Q q).toAlgHom.comp
    (@actionBrauerHomomorphism Q
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
      inferInstance inferInstance inferInstance
      (fixedNormalizerCosetConjugateCentralizerAction Q q) hQ)

theorem fixedNormalizerCosetExternalBrauerHomomorphism_conjugatedFactorOrbitFixed
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    fixedNormalizerCosetExternalBrauerHomomorphism Q hQ q
        (fixedNormalizerCosetConjugatedFactorOrbitFixed Q hQ B x q) =
      factorOrbitLargerCentralizerTraceTerm Q hQ B x q := by
  letI := fixedNormalizerCosetConjugateCentralizerAction Q q
  ext c
  rw [factorOrbitLargerCentralizerTraceTerm_coeff]
  change ((fixedNormalizerCosetActionFixedGroupAlgebraEquiv Q q)
      ((@actionBrauerHomomorphism Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
        inferInstance inferInstance inferInstance
        (fixedNormalizerCosetConjugateCentralizerAction Q q) hQ)
        (fixedNormalizerCosetConjugatedFactorOrbitFixed Q hQ B x q))).coeff c = _
  change ((MonoidAlgebra.domCongr BrauerField BrauerField
      (fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q))
      ((@actionBrauerHomomorphism Q
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
        inferInstance inferInstance inferInstance
        (fixedNormalizerCosetConjugateCentralizerAction Q q) hQ)
        (fixedNormalizerCosetConjugatedFactorOrbitFixed Q hQ B x q))).coeff c = _
  rw [MonoidAlgebra.coeff_domCongr]
  change (actionBrauerProjection Q
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
      (fixedNormalizerCosetConjugatedFactorOrbitFixed Q hQ B x q)).coeff
        ((fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q).symm c) = _
  rw [actionBrauerProjection_coeff]
  dsimp only [fixedNormalizerCosetConjugatedFactorOrbitFixed,
    fixedNormalizerCosetConjugatedFactorOrbitSum,
    fixedNormalizerCosetCentralizerGroupAlgebraConjugation]
  rw [MonoidAlgebra.coeff_domCongr]
  let cQ : Subgroup.centralizer (Q : Set G) :=
    (fixedNormalizerCosetCentralizerConjugationEquiv Q q).symm
      ((fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q).symm c).1
  have hlift := normalizerCentralizerCoefficientRestriction_lift Q
    (brauerImageFactorOrbitSumCenter Q hQ B x)
    (fun n ↦ normalizerCentralizerGroupAlgebraConjugation_factorOrbitSum
      Q hQ B n x)
  have hcoeff := congrArg
    (fun z : MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) ↦
      z.coeff cQ) hlift
  change (factorOrbitNormalizerCenter Q hQ B x).1.coeff
      (centralizerToNormalizerMonoidHom Q cQ) =
    (brauerImageFactorOrbitSum Q hQ B x).coeff cQ at hcoeff
  have hargument :
      traceSupportCentralizerConjugateToNormalizerMonoidHom Q q c =
        centralizerToNormalizerMonoidHom Q cQ := by
    apply Subtype.ext
    rfl
  rw [hargument]
  exact hcoeff.symm

end

end Submission
