import Submission.NormalPSubgroupBrauerKernel

namespace Submission

noncomputable section

theorem idempotent_eq_zero_of_brauerHomomorphismCenter_eq_zero_of_normal_isPGroup_two
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup 2 Q)
    (z : ModularGroupAlgebraCenter G) (hz : IsIdempotentElem z)
    (hbrauer : brauerHomomorphismCenter Q hQ z = 0) :
    z = 0 := by
  exact hz.eq_zero_of_isNilpotent
    (brauerHomomorphismCenter_kernel_isNilpotent_of_normal_isPGroup_two
      Q hQ z hbrauer)

theorem idempotent_eq_of_brauerHomomorphismCenter_eq_of_normal_isPGroup_two
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup 2 Q)
    (z w : ModularGroupAlgebraCenter G)
    (hz : IsIdempotentElem z) (hw : IsIdempotentElem w)
    (hbrauer : brauerHomomorphismCenter Q hQ z =
      brauerHomomorphismCenter Q hQ w) :
    z = w := by
  apply eq_of_isNilpotent_sub_of_isIdempotentElem hz hw
  apply brauerHomomorphismCenter_kernel_isNilpotent_of_normal_isPGroup_two
    Q hQ (z - w)
  rw [map_sub, hbrauer, sub_self]

end

end Submission
