import Submission.BrauerImageFactorAlgebra

namespace Submission

open scoped BigOperators
noncomputable section

attribute [local instance] Fintype.ofFinite
local instance brauerImageFactorOrbitSumDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

noncomputable def brauerImageFactorOrbitFinset
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    Finset (BrauerImagePrimitiveFactor Q hQ B) :=
  Finset.univ.image fun n : Subgroup.normalizer (Q : Set G) => n • x

theorem mem_brauerImageFactorOrbitFinset
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B) :
    y ∈ brauerImageFactorOrbitFinset Q hQ B x ↔
      ∃ n : Subgroup.normalizer (Q : Set G), n • x = y := by
  simp [brauerImageFactorOrbitFinset]

theorem self_mem_brauerImageFactorOrbitFinset
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    x ∈ brauerImageFactorOrbitFinset Q hQ B x := by
  rw [mem_brauerImageFactorOrbitFinset]
  exact ⟨1, one_smul _ x⟩

noncomputable def brauerImageFactorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) :=
  ∑ y ∈ brauerImageFactorOrbitFinset Q hQ B x, y.1

private theorem primitiveFactorFinsetSum_isIdempotent
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    (factors : Finset (BrauerImagePrimitiveFactor Q hQ B)) :
    IsIdempotentElem (∑ x ∈ factors, x.1) := by
  induction factors using Finset.induction_on with
  | empty => simp [IsIdempotentElem]
  | @insert x factors hx ih =>
      have hxRight : x.1 * (∑ y ∈ factors, y.1) = 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro y hy
        apply brauerImagePrimitiveFactor_mul_eq_zero_of_ne
        intro hxy
        exact hx (hxy ▸ hy)
      have hxLeft : (∑ y ∈ factors, y.1) * x.1 = 0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro y hy
        apply brauerImagePrimitiveFactor_mul_eq_zero_of_ne
        intro hyx
        exact hx (hyx ▸ hy)
      rw [Finset.sum_insert hx]
      change (x.1 + ∑ y ∈ factors, y.1) *
          (x.1 + ∑ y ∈ factors, y.1) =
        x.1 + ∑ y ∈ factors, y.1
      noncomm_ring [x.2.1.1.eq, ih.eq, hxRight, hxLeft]

theorem brauerImageFactorOrbitSum_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    IsIdempotentElem (brauerImageFactorOrbitSum Q hQ B x) :=
  primitiveFactorFinsetSum_isIdempotent
    (brauerImageFactorOrbitFinset Q hQ B x)

theorem brauerImageFactorOrbitSum_central
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    ∀ z, brauerImageFactorOrbitSum Q hQ B x * z =
      z * brauerImageFactorOrbitSum Q hQ B x := by
  intro z
  simp only [brauerImageFactorOrbitSum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact y.2.1.2.1 z

theorem brauerImage_mul_factorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
        brauerImageFactorOrbitSum Q hQ B x =
      brauerImageFactorOrbitSum Q hQ B x := by
  simp only [brauerImageFactorOrbitSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact brauerImage_mul_primitiveFactor Q hQ B y

theorem brauerImageFactorOrbitSum_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    brauerImageFactorOrbitSum Q hQ B x ≠ 0 := by
  have hproduct : brauerImageFactorOrbitSum Q hQ B x * x.1 = x.1 := by
    simp only [brauerImageFactorOrbitSum, Finset.sum_mul]
    rw [Finset.sum_eq_single x]
    · exact x.2.1.1.eq
    · intro y hy hyx
      exact brauerImagePrimitiveFactor_mul_eq_zero_of_ne hyx
    · exact fun hnotMem =>
        (hnotMem (self_mem_brauerImageFactorOrbitFinset Q hQ B x)).elim
  intro hzero
  have hproductZero := congrArg (fun z => z * x.1) hzero
  rw [hproduct, zero_mul] at hproductZero
  exact x.2.1.2.2.1 hproductZero

end

end Submission
