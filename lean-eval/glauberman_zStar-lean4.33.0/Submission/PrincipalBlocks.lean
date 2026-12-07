import Submission.BrauerPairs

namespace Submission

noncomputable section

def principalBlock
    (G : Type*) [Group G] [Finite G] : BrauerBlock G :=
  Quotient.mk' (Sum.inl (trivialOrdinaryIrrep G) : BlockVertex G)

def PrincipalOrdinaryIrrep
    (G : Type*) [Group G] [Finite G] :=
  {χ : OrdinaryIrrep G //
    Quotient.mk' (Sum.inl χ : BlockVertex G) = principalBlock G}

namespace PrincipalOrdinaryIrrep

noncomputable instance instFintype
    (G : Type*) [Group G] [Finite G] : Fintype (PrincipalOrdinaryIrrep G) := by
  classical
  exact Subtype.fintype _

end PrincipalOrdinaryIrrep

def principalTrivialOrdinaryIrrep
    (G : Type*) [Group G] [Finite G] : PrincipalOrdinaryIrrep G :=
  ⟨trivialOrdinaryIrrep G, rfl⟩

def PrincipalBrauerIrrep
    (G : Type*) [Group G] [Finite G] :=
  {φ : BrauerIrrep G //
    Quotient.mk' (Sum.inr φ : BlockVertex G) = principalBlock G}

namespace PrincipalBrauerIrrep

noncomputable instance instFintype
    (G : Type*) [Group G] [Finite G] : Fintype (PrincipalBrauerIrrep G) := by
  classical
  exact Subtype.fintype _

end PrincipalBrauerIrrep

end
end Submission
