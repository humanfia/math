import Submission.BrauerSuzukiExt.Endpoint
import Submission.BrauerSuzukiExt.Principal

namespace Submission.BrauerSuzukiExt.Closing

/-- On a finite simple group, translating the principal component by a
noncentral involution cannot give a central group-algebra element. -/
theorem principal_translate_not_mem_center_of_isSimple
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (t : G) (ht : orderOf t = 2)
    (htNotCenter : t ∉ Subgroup.center G) :
    MonoidAlgebra.single t 1 *
          (Modular.principalGroupAlgebraIdempotent G :
            MonoidAlgebra (ZMod 2) G) ∉
        Subring.center (MonoidAlgebra (ZMod 2) G) := by
  intro htCentral
  let p : MonoidAlgebra (ZMod 2) G :=
    Modular.principalGroupAlgebraIdempotent G
  have hpAugmentation :
      Modular.groupAlgebraAugmentation p = 1 :=
    Modular.principalGroupAlgebraIdempotent_augmentation G
  have hpCentral :
      p ∈ Subring.center (MonoidAlgebra (ZMod 2) G) :=
    (Modular.principalGroupAlgebraIdempotent G).property
  have htQuotient :
      (QuotientGroup.mk t :
          G ⧸ LeanEval.GroupTheory.Defs.oddCore G) ∈
        Subgroup.center
          (G ⧸ LeanEval.GroupTheory.Defs.oddCore G) :=
    Modular.mem_center_mod_oddCore_of_central_groupAlgebra_vector
      t p hpAugmentation hpCentral (by
        simpa only [p] using htCentral)
  have hOddCore :
      LeanEval.GroupTheory.Defs.oddCore G = ⊥ :=
    Endpoint.oddCore_eq_bot_of_isSimple_of_orderOf_eq_two t ht
  exact htNotCenter
    (Endpoint.mem_center_of_quotient_oddCore_of_oddCore_eq_bot
      t hOddCore htQuotient)

/-- Equality of all principal-component translates of conjugate involutions
makes the distinguished translate central. -/
theorem principal_translate_mem_center_of_conjugate_translates_eq
    {G : Type*} [Group G] [Finite G]
    (t : G)
    (hTranslate :
      ∀ a : ClassSum.conjugateClass G t,
        (Modular.principalGroupAlgebraIdempotent G :
            MonoidAlgebra (ZMod 2) G) *
              MonoidAlgebra.single a.1 1 =
          (Modular.principalGroupAlgebraIdempotent G :
            MonoidAlgebra (ZMod 2) G) *
              MonoidAlgebra.single t 1) :
    MonoidAlgebra.single t 1 *
          (Modular.principalGroupAlgebraIdempotent G :
            MonoidAlgebra (ZMod 2) G) ∈
        Subring.center (MonoidAlgebra (ZMod 2) G) := by
  let p : MonoidAlgebra (ZMod 2) G :=
    Modular.principalGroupAlgebraIdempotent G
  have hpCentral :
      p ∈ Subring.center (MonoidAlgebra (ZMod 2) G) :=
    (Modular.principalGroupAlgebraIdempotent G).property
  have hpComm (z : MonoidAlgebra (ZMod 2) G) :
      p * z = z * p :=
    (Subring.mem_center_iff.mp hpCentral z).symm
  rw [Subring.mem_center_iff]
  intro z
  apply MonoidAlgebra.induction_on z
  · intro g
    change
      MonoidAlgebra.single g 1 *
            (MonoidAlgebra.single t 1 * p) =
        (MonoidAlgebra.single t 1 * p) *
          MonoidAlgebra.single g 1
    symm
    let a : ClassSum.conjugateClass G t :=
      ⟨g⁻¹ * t * g,
        isConj_iff.mpr ⟨g⁻¹, by simp only [inv_inv]⟩⟩
    have h := hTranslate a
    dsimp only [a] at h
    change
        p * MonoidAlgebra.single (g⁻¹ * t * g) 1 =
        p * MonoidAlgebra.single t 1 at h
    calc
      (MonoidAlgebra.single t 1 * p) *
            MonoidAlgebra.single g 1 =
          p * (MonoidAlgebra.single t 1 *
            MonoidAlgebra.single g 1) := by
        rw [← hpComm (MonoidAlgebra.single t 1), mul_assoc]
      _ = p * MonoidAlgebra.single (t * g) 1 := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      _ = p * (MonoidAlgebra.single g 1 *
            MonoidAlgebra.single (g⁻¹ * t * g) 1) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
        congr 2
        group
      _ = (p * MonoidAlgebra.single g 1) *
            MonoidAlgebra.single (g⁻¹ * t * g) 1 := by
        exact (mul_assoc _ _ _).symm
      _ = (MonoidAlgebra.single g 1 * p) *
            MonoidAlgebra.single (g⁻¹ * t * g) 1 := by
        rw [hpComm (MonoidAlgebra.single g 1)]
      _ = MonoidAlgebra.single g 1 *
            (p * MonoidAlgebra.single (g⁻¹ * t * g) 1) := by
        exact mul_assoc _ _ _
      _ = MonoidAlgebra.single g 1 *
            (p * MonoidAlgebra.single t 1) := by rw [h]
      _ = MonoidAlgebra.single g 1 *
            (MonoidAlgebra.single t 1 * p) := by
        rw [hpComm (MonoidAlgebra.single t 1)]
  · intro x y hx hy
    simp only [mul_add, add_mul, hx, hy]
  · intro r x hx
    simp only [smul_mul_assoc, mul_smul_comm, hx]

end Submission.BrauerSuzukiExt.Closing
