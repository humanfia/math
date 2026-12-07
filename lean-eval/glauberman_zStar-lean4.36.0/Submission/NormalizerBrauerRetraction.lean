import Submission.NormalPSubgroupBrauerIdempotents
import Submission.NormalizerInvariantCenterLift

namespace Submission

noncomputable section

abbrev normalizerSubgroup
    {G : Type} [Group G] (Q : Subgroup G) :
    Subgroup (Subgroup.normalizer (Q : Set G)) :=
  Q.subgroupOf (Subgroup.normalizer (Q : Set G))

theorem normalizerSubgroup_isPGroup
    {G : Type} [Group G] (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    IsPGroup 2 (normalizerSubgroup Q) :=
  hQ.of_equiv (Subgroup.subgroupOfEquivOfLe Q.le_normalizer).symm

theorem normalizerSubgroup_centralizer_eq
    {G : Type} [Group G] (Q : Subgroup G) :
    Subgroup.centralizer (normalizerSubgroup Q :
        Set (Subgroup.normalizer (Q : Set G))) =
      (Subgroup.centralizer (Q : Set G)).subgroupOf
        (Subgroup.normalizer (Q : Set G)) := by
  ext n
  constructor
  · intro hn
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    intro q hq
    let qn : Subgroup.normalizer (Q : Set G) :=
      ⟨q, Q.le_normalizer hq⟩
    have hqn : qn ∈ normalizerSubgroup Q := hq
    have hcomm := (Subgroup.mem_centralizer_iff.mp hn) qn hqn
    exact congrArg Subtype.val hcomm
  · intro hn
    rw [Subgroup.mem_subgroupOf] at hn
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    apply Subtype.ext
    exact (Subgroup.mem_centralizer_iff.mp hn) q.1 hq

noncomputable def normalizerSubgroupCentralizerMulEquiv
    {G : Type} [Group G] (Q : Subgroup G) :
    Subgroup.centralizer (normalizerSubgroup Q :
        Set (Subgroup.normalizer (Q : Set G))) ≃*
      Subgroup.centralizer (Q : Set G) :=
  (MulEquiv.subgroupCongr (normalizerSubgroup_centralizer_eq Q)).trans
    (Subgroup.subgroupOfEquivOfLe
      (Subgroup.centralizer_le_normalizer (Q : Set G)))

noncomputable def normalizerSubgroupCentralizerAlgEquiv
    {G : Type} [Group G] (Q : Subgroup G) :
    MonoidAlgebra BrauerField
        (Subgroup.centralizer (normalizerSubgroup Q :
          Set (Subgroup.normalizer (Q : Set G)))) ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) :=
  MonoidAlgebra.domCongr BrauerField BrauerField
    (normalizerSubgroupCentralizerMulEquiv Q)

theorem normalizerSubgroupCentralizerAlgEquiv_brauerHomomorphismCenter_lift
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (z : ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)))
    (hz : IsNormalizerInvariantCenter Q z) :
    normalizerSubgroupCentralizerAlgEquiv Q
        (brauerHomomorphismCenter (normalizerSubgroup Q)
          (normalizerSubgroup_isPGroup Q hQ)
          (normalizerInvariantCenterLift Q z hz)).1 = z.1 := by
  ext c
  simp [normalizerSubgroupCentralizerAlgEquiv,
    normalizerSubgroupCentralizerMulEquiv,
    brauerHomomorphismCenter, brauerHomomorphism,
    modularCenterToBrauerFixed, brauerProjection,
    normalizerInvariantCenterLift, centralizerToNormalizerGroupAlgebra]
  apply Finsupp.mapDomain_apply_of_injective
  intro x y hxy
  apply Subtype.ext
  exact congrArg
    (fun n : Subgroup.normalizer (Q : Set G) => (n : G)) hxy

end

end Submission
