import Submission.BrauerHomomorphism

namespace Submission

noncomputable section

def IsBrauerPair {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (b : BrauerBlock (Subgroup.centralizer (Q : Set G)))
    (B : BrauerBlock G) : Prop :=
  ∃ hQ : IsPGroup 2 Q,
    brauerHomomorphism Q hQ (blockIdempotentFixed Q B) * blockIdempotent b ≠ 0

def IsDefectGroup {G : Type} [Group G] [Finite G]
    (B : BrauerBlock G) (D : Subgroup G) : Prop :=
  IsPGroup 2 D ∧ (∃ b, IsBrauerPair D b B) ∧
    ∀ Q b, IsBrauerPair Q b B → D ≤ Q → Q = D

end
end Submission
