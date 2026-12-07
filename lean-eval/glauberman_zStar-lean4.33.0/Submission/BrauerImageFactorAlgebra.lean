import Submission.ThirdMainOrbitCollapse

namespace Submission

noncomputable section

theorem brauerImage_mul_primitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    brauerHomomorphism Q hQ (blockIdempotentFixed Q B) * x.1 = x.1 := by
  let image := brauerHomomorphism Q hQ (blockIdempotentFixed Q B)
  let product := image * x.1
  have hproductIdempotent : IsIdempotentElem product := by
    have himageIdempotent :=
      brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B
    have hxComm : x.1 * image = image * x.1 := x.2.1.2.1 image
    change (image * x.1) * (image * x.1) = image * x.1
    calc
      (image * x.1) * (image * x.1) =
          image * (x.1 * image) * x.1 := by group
      _ = image * (image * x.1) * x.1 := by rw [hxComm]
      _ = (image * image) * (x.1 * x.1) := by group
      _ = image * x.1 := by
        rw [himageIdempotent.eq, x.2.1.1.eq]
  have hproductCentral : ∀ z, product * z = z * product := by
    intro z
    dsimp only [product]
    rw [mul_assoc, x.2.1.2.1 z, ← mul_assoc,
      brauerHomomorphism_blockIdempotent_central Q hQ B z, mul_assoc]
  have hproductLe : product * x.1 = product := by
    dsimp only [product]
    rw [mul_assoc, x.2.1.1.eq]
  rcases x.2.1.2.2.2 product hproductIdempotent hproductCentral
      hproductLe with hzero | heq
  · exact (x.2.2 hzero).elim
  · exact heq

theorem brauerImagePrimitiveFactor_eq_of_mul_ne_zero
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    {x y : BrauerImagePrimitiveFactor Q hQ B}
    (hxy : x.1 * y.1 ≠ 0) : x = y := by
  apply Subtype.ext
  exact primitiveCentralIdempotent_eq_of_mul_ne_zero
    x.2.1 y.2.1 hxy

theorem brauerImagePrimitiveFactor_mul_eq_zero_of_ne
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    {x y : BrauerImagePrimitiveFactor Q hQ B} (hxy : x ≠ y) :
    x.1 * y.1 = 0 := by
  by_contra hproduct
  exact hxy (brauerImagePrimitiveFactor_eq_of_mul_ne_zero hproduct)

end

end Submission
