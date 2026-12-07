import Submission.IntegralBrauerProjection

namespace Submission

noncomputable section

theorem monoidAlgebra_subgroupRestriction_central
    {R G : Type*} [CommSemiring R] [Group G]
    (H : Subgroup G) (x : MonoidAlgebra R G)
    (hx : ∀ z, x * z = z * x) :
    ∀ z : MonoidAlgebra R H,
      MonoidAlgebra.comapDomain (fun h : H => (h : G))
          Subtype.val_injective x * z =
        z * MonoidAlgebra.comapDomain (fun h : H => (h : G))
          Subtype.val_injective x := by
  intro z
  induction z using MonoidAlgebra.induction_on with
  | of h =>
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro d
      have hcomm := congrArg
        (fun y : MonoidAlgebra R G => y.coeff (d : G))
        (hx (MonoidAlgebra.single (h : G) 1))
      simpa using hcomm
  | add left right hleft hright =>
      rw [mul_add, add_mul, hleft, hright]
  | smul r element helement =>
      simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using
        congrArg (fun z => r • z) helement

theorem integralBlockCentralizerRestriction_central
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (B : BrauerBlock G) :
    ∀ z : MonoidAlgebra BrauerWittRing
        (Subgroup.centralizer (Q : Set G)),
      integralBlockCentralizerRestriction Q B * z =
        z * integralBlockCentralizerRestriction Q B := by
  simpa [integralBlockCentralizerRestriction] using
    monoidAlgebra_subgroupRestriction_central
      (Subgroup.centralizer (Q : Set G))
      (integralBlockIdempotent B) (integralBlockIdempotent_central B)

end

end Submission
