import Submission.PrincipalSylowBrauerPair

namespace Submission

noncomputable section

theorem principalBlock_sylow_isDefectGroup
    {G : Type} [Group G] [Finite G] (P : Sylow 2 G) :
    IsDefectGroup (principalBlock G) P := by
  refine ⟨P.isPGroup', principalBlock_sylow_brauerPair P, ?_⟩
  intro Q b hpair hPQ
  obtain ⟨hQ, _⟩ := hpair
  exact P.is_maximal' hQ hPQ

end

end Submission
