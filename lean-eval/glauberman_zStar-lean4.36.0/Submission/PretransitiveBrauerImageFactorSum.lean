import Submission.CentralIdempotentPrimitiveDecomposition
import Submission.BrauerFactorOrbitRecursion

namespace Submission

noncomputable section

open scoped BigOperators

local instance pretransitiveBrauerImageFactorSumDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem exists_brauerImagePrimitiveFactor_finset_sum_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    ∃ factors : Finset (BrauerImagePrimitiveFactor Q hQ B),
      ∑ y ∈ factors, y.1 =
        brauerHomomorphism Q hQ (blockIdempotentFixed Q B) := by
  let image := brauerHomomorphism Q hQ (blockIdempotentFixed Q B)
  have himageIdempotent : IsIdempotentElem image :=
    brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B
  have himageCentral : ∀ z, image * z = z * image :=
    brauerHomomorphism_blockIdempotent_central Q hQ B
  obtain ⟨rawFactors, hrawFactors, hrawSum⟩ :=
    exists_primitiveCentralIdempotent_finset_sum_eq
      image himageIdempotent himageCentral
  let packageFactor : {f // f ∈ rawFactors} ↪
      BrauerImagePrimitiveFactor Q hQ B :=
    { toFun := fun f ↦ ⟨f.1, (hrawFactors f.1 f.2).1, by
        have himageFactor : image * f.1 = f.1 :=
          (himageCentral f.1).trans (hrawFactors f.1 f.2).2
        rw [himageFactor]
        exact (hrawFactors f.1 f.2).1.2.2.1⟩
      inj' := by
        intro f g hfg
        apply Subtype.ext
        exact congrArg
          (fun y : BrauerImagePrimitiveFactor Q hQ B ↦ y.1) hfg }
  let factors := rawFactors.attach.map packageFactor
  refine ⟨factors, ?_⟩
  dsimp only [factors]
  rw [Finset.sum_map]
  change (∑ f ∈ rawFactors.attach,
    (f.1 : MonoidAlgebra BrauerField
      (Subgroup.centralizer (Q : Set G)))) = image
  exact (Finset.sum_attach rawFactors (fun f ↦ f)).trans hrawSum

theorem mem_primitiveFactor_finset_of_sum_eq_brauerImage
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (factors : Finset (BrauerImagePrimitiveFactor Q hQ B))
    (hsum : ∑ z ∈ factors, z.1 =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
    (y : BrauerImagePrimitiveFactor Q hQ B) :
    y ∈ factors := by
  by_contra hy
  have hproducts : (∑ z ∈ factors, z.1 * y.1) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    apply brauerImagePrimitiveFactor_mul_eq_zero_of_ne
    intro hzy
    exact hy (hzy ▸ hz)
  have hmapped := congrArg
    (fun z : MonoidAlgebra BrauerField
        (Subgroup.centralizer (Q : Set G)) ↦ z * y.1) hsum
  rw [Finset.sum_mul, hproducts,
    brauerImage_mul_primitiveFactor Q hQ B y] at hmapped
  exact y.2.1.2.2.1 hmapped.symm

theorem brauerImageFactorOrbitFinset_eq_primitiveFactor_finset_of_pretransitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (hpretransitive : MulAction.IsPretransitive
      (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ B))
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (factors : Finset (BrauerImagePrimitiveFactor Q hQ B))
    (hsum : ∑ z ∈ factors, z.1 =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) :
    brauerImageFactorOrbitFinset Q hQ B x = factors := by
  apply Finset.ext
  intro y
  constructor
  · intro _
    exact mem_primitiveFactor_finset_of_sum_eq_brauerImage
      Q hQ B factors hsum y
  · intro _
    rw [mem_brauerImageFactorOrbitFinset]
    exact hpretransitive.exists_smul_eq x y

theorem brauerImageFactorOrbitSum_eq_brauerImage_of_isPretransitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (hpretransitive : MulAction.IsPretransitive
      (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ B))
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    brauerImageFactorOrbitSum Q hQ B x =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) := by
  obtain ⟨factors, hsum⟩ :=
    exists_brauerImagePrimitiveFactor_finset_sum_eq Q hQ B
  rw [brauerImageFactorOrbitSum,
    brauerImageFactorOrbitFinset_eq_primitiveFactor_finset_of_pretransitive
      Q hQ B hpretransitive x factors hsum]
  exact hsum

theorem brauerImageFactorOrbitSum_eq_brauerImage_of_pretransitiveAt
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hpretransitive : BrauerFactorOrbitPretransitiveAt Q)
    (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    brauerImageFactorOrbitSum Q hQ B x =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) :=
  brauerImageFactorOrbitSum_eq_brauerImage_of_isPretransitive
    Q hQ B (hpretransitive hQ B) x

end

end Submission
