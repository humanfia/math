import Submission.LocalBrauerWittFilter

namespace Submission

noncomputable section

noncomputable def localBrauerTwoAdicBlockFilter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    MonoidAlgebra OrdinaryTwoAdicField
      (Subgroup.centralizer (Q : Set G)) :=
  MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
    (algebraMap BrauerWittRing OrdinaryTwoAdicField)
    (localBrauerWittBlockFilter Q hQ B)

theorem localBrauerTwoAdicBlockFilter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    IsIdempotentElem (localBrauerTwoAdicBlockFilter Q hQ B) :=
  (localBrauerWittBlockFilter_isIdempotent Q hQ B).map _

theorem localBrauerTwoAdicBlockFilter_central
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G) :
    ∀ z : MonoidAlgebra OrdinaryTwoAdicField
        (Subgroup.centralizer (Q : Set G)),
      localBrauerTwoAdicBlockFilter Q hQ B * z =
        z * localBrauerTwoAdicBlockFilter Q hQ B :=
  monoidAlgebra_mapRingHom_central _ _
    (localBrauerWittBlockFilter_central Q hQ B)

theorem localBrauerTwoAdicBlockFilter_action_eq_zero_or_one
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    ordinaryTwoAdicGroupAlgebraAction ψ
          (localBrauerTwoAdicBlockFilter Q hQ B) = 0 ∨
      ordinaryTwoAdicGroupAlgebraAction ψ
          (localBrauerTwoAdicBlockFilter Q hQ B) = 1 :=
  ordinaryTwoAdicCentralIdempotent_action_eq_zero_or_one ψ
    (localBrauerTwoAdicBlockFilter Q hQ B)
    (localBrauerTwoAdicBlockFilter_isIdempotent Q hQ B)
    (localBrauerTwoAdicBlockFilter_central Q hQ B)

end

end Submission
