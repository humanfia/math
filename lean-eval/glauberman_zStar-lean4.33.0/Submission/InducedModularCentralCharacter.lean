import Submission.BrauerImageFactorCentralCharacter

namespace Submission

noncomputable section

noncomputable def centralizerGroupAlgebraEmbedding
    {G : Type} [Group G] (Q : Subgroup G) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) →ₐ[BrauerField]
      MonoidAlgebra BrauerField G :=
  MonoidAlgebra.mapDomainAlgHom BrauerField BrauerField
    (Subgroup.centralizer (Q : Set G)).subtype

noncomputable def centralizerGroupAlgebraFixedEmbedding
    {G : Type} [Group G] (Q : Subgroup G) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) →ₐ[BrauerField]
      brauerFixedSubalgebra Q :=
  (centralizerGroupAlgebraEmbedding Q).codRestrict
    (brauerFixedSubalgebra Q) fun x ↦ by
      rw [mem_brauerFixedSubalgebra]
      intro q
      induction x using MonoidAlgebra.induction_on with
      | of c =>
          simp only [centralizerGroupAlgebraEmbedding,
            MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
            MonoidAlgebra.mapDomain_single]
          change groupAlgebraConjugation (q : G)
              (MonoidAlgebra.single (c : G) 1) =
            MonoidAlgebra.single (c : G) 1
          rw [groupAlgebraConjugation_apply]
          simp only [MonoidAlgebra.single_mul_single, one_mul]
          congr 1
          have hc := (Subgroup.mem_centralizer_iff.mp c.property)
            (q : G) q.property
          calc
            (q : G) * (c : G) * (q : G)⁻¹ =
                (c : G) * (q : G) * (q : G)⁻¹ := by rw [hc]
            _ = c := by rw [mul_assoc, mul_inv_cancel, mul_one]
      | add x y hx hy => simp [map_add, hx, hy]
      | smul r x hx => simp [map_smul, hx]

theorem brauerHomomorphism_centralizerGroupAlgebraFixedEmbedding
    {G : Type} [Group G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (x : MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G))) :
    brauerHomomorphism Q hQ
        (centralizerGroupAlgebraFixedEmbedding Q x) = x := by
  ext c
  change (brauerProjection Q
    (centralizerGroupAlgebraFixedEmbedding Q x)).coeff c = x.coeff c
  rw [brauerProjection_coeff]
  simp [centralizerGroupAlgebraFixedEmbedding,
    centralizerGroupAlgebraEmbedding]

noncomputable def modularCenterToBrauerFixed
    {G : Type} [Group G] (Q : Subgroup G) :
    ModularGroupAlgebraCenter G →ₐ[BrauerField] brauerFixedSubalgebra Q :=
  (Subalgebra.val (Subalgebra.center BrauerField
    (MonoidAlgebra BrauerField G))).codRestrict
      (brauerFixedSubalgebra Q) fun z ↦ by
        rw [mem_brauerFixedSubalgebra]
        intro q
        rw [groupAlgebraConjugation_apply]
        calc
          MonoidAlgebra.single (q : G) 1 * z.1 *
              MonoidAlgebra.single (q : G)⁻¹ 1 =
            z.1 * MonoidAlgebra.single (q : G) 1 *
              MonoidAlgebra.single (q : G)⁻¹ 1 := by
                rw [Subalgebra.mem_center_iff.mp z.2]
          _ = z.1 := by
            rw [mul_assoc, MonoidAlgebra.single_mul_single,
              mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def, mul_one]

noncomputable def brauerHomomorphismCenter
    {G : Type} [Group G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    ModularGroupAlgebraCenter G →ₐ[BrauerField]
      ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)) :=
  ((brauerHomomorphism Q hQ).comp
    (modularCenterToBrauerFixed Q)).codRestrict
      (Subalgebra.center BrauerField
        (MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G))))
      fun z ↦ by
        rw [Subalgebra.mem_center_iff]
        intro x
        have hcomm :
            centralizerGroupAlgebraFixedEmbedding Q x *
                modularCenterToBrauerFixed Q z =
              modularCenterToBrauerFixed Q z *
                centralizerGroupAlgebraFixedEmbedding Q x := by
          apply Subtype.ext
          exact Subalgebra.mem_center_iff.mp z.2
            (centralizerGroupAlgebraEmbedding Q x)
        have himage := congrArg (brauerHomomorphism Q hQ) hcomm
        change x * brauerHomomorphism Q hQ
            (modularCenterToBrauerFixed Q z) =
          brauerHomomorphism Q hQ (modularCenterToBrauerFixed Q z) * x
        simpa only [map_mul,
          brauerHomomorphism_centralizerGroupAlgebraFixedEmbedding] using himage

noncomputable def inducedModularCentralCharacter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    ModularGroupAlgebraCenter G →ₐ[BrauerField] BrauerField :=
  (modularCentralCharacter φ).comp (brauerHomomorphismCenter Q hQ)

theorem inducedModularCentralCharacter_block_eq_one_of_primitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hφ : Quotient.mk' (Sum.inr φ :
        BlockVertex (Subgroup.centralizer (Q : Set G))) =
      brauerImagePrimitiveFactorBlock x) :
    inducedModularCentralCharacter Q hQ φ (blockIdempotentCenter B) = 1 := by
  have hfactor : modularCentralCharacter φ
      (brauerImagePrimitiveFactorCenter x) = 1 := by
    rw [modularCentralCharacter_primitiveFactor, if_pos hφ]
  have hproduct : brauerHomomorphismCenter Q hQ
        (blockIdempotentCenter B) * brauerImagePrimitiveFactorCenter x =
      brauerImagePrimitiveFactorCenter x := by
    apply Subtype.ext
    exact brauerImage_mul_primitiveFactor Q hQ B x
  have himage := congrArg (modularCentralCharacter φ) hproduct
  rw [map_mul, hfactor, mul_one] at himage
  change modularCentralCharacter φ
    (brauerHomomorphismCenter Q hQ (blockIdempotentCenter B)) = 1
  exact himage

end

end Submission
