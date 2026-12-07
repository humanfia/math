import Submission.InvolutionPowersNormalizer

namespace Submission

noncomputable section

theorem groupAlgebraConjugation_eq_self_of_central
    {G : Type} [Group G]
    (g : G) (x : MonoidAlgebra BrauerField G)
    (hx : ∀ z, x * z = z * x) :
    groupAlgebraConjugation g x = x := by
  rw [groupAlgebraConjugation_apply]
  calc
    MonoidAlgebra.single g 1 * x * MonoidAlgebra.single g⁻¹ 1 =
        x * MonoidAlgebra.single g 1 * MonoidAlgebra.single g⁻¹ 1 := by
      rw [hx]
    _ = x := by
      rw [mul_assoc, MonoidAlgebra.single_mul_single]
      simp only [mul_inv_cancel, mul_one]
      rw [← MonoidAlgebra.one_def, mul_one]

theorem groupAlgebraConjugation_blockIdempotent
    {G : Type} [Group G] [Finite G]
    (g : G) (b : BrauerBlock G) :
    groupAlgebraConjugation g (blockIdempotent b) = blockIdempotent b :=
  groupAlgebraConjugation_eq_self_of_central g (blockIdempotent b)
    (blockIdempotent_mem_center b)

end

end Submission
