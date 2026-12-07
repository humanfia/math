import Submission.NormalizerInvariantFactorOrbit
import Submission.InvolutionBrauerQuotient

namespace Submission

noncomputable section

theorem normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_eq_restriction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (a : ModularGroupAlgebraCenter (Subgroup.normalizer (Q : Set G))) :
    normalizerSubgroupCentralizerAlgEquiv Q
        (brauerHomomorphismCenter (normalizerSubgroup Q)
          (normalizerSubgroup_isPGroup Q hQ) a).1 =
      normalizerCentralizerCoefficientRestriction Q a.1 := by
  ext c
  simp [normalizerSubgroupCentralizerAlgEquiv,
    normalizerSubgroupCentralizerMulEquiv,
    brauerHomomorphismCenter, brauerHomomorphism,
    modularCenterToBrauerFixed, brauerProjection,
    normalizerCentralizerCoefficientRestriction]
  congr 1

theorem normalizerCentralizerCoefficientRestriction_invariant_of_central
    {G : Type} [Group G]
    (Q : Subgroup G)
    (a : MonoidAlgebra BrauerField (Subgroup.normalizer (Q : Set G)))
    (ha : ∀ z, a * z = z * a)
    (n : Subgroup.normalizer (Q : Set G)) :
    normalizerCentralizerGroupAlgebraConjugation Q n
        (normalizerCentralizerCoefficientRestriction Q a) =
      normalizerCentralizerCoefficientRestriction Q a := by
  ext c
  have hcomm : MonoidAlgebra.single n⁻¹ 1 * a =
      a * MonoidAlgebra.single n⁻¹ 1 := (ha _).symm
  have hcoeff := monoidAlgebra_coeff_conj_eq_of_commute_single
    n⁻¹ a hcomm (centralizerToNormalizerMonoidHom Q c)
  simp [normalizerCentralizerGroupAlgebraConjugation,
    normalizerCentralizerConjugation,
    normalizerCentralizerCoefficientRestriction]
  convert hcoeff using 1
  congr 1
  apply Subtype.ext
  simp
  rfl

end

end Submission
