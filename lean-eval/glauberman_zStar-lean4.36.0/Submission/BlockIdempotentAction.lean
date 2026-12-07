import Submission.IntegralBlockIdempotent

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem blockIdempotent_action
    {G : Type} [Group G] [Finite G]
    (B : BrauerBlock G) (φ : BrauerIrrep G) :
    modularGroupAlgebraAction φ (blockIdempotent B) =
      if Quotient.mk' (Sum.inr φ : BlockVertex G) = B then 1 else 0 := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  by_cases hmem : Quotient.mk' (Sum.inr φ : BlockVertex G) = B
  · rw [if_pos hmem]
    exact (blockIdempotent_represents B φ).mp hmem
  · rw [if_neg hmem]
    rcases irreducible_groupAlgebraAction_eq_zero_or_one
      (FDRep.ρ φ.rep) (blockIdempotent B)
      (blockIdempotent_primitive B).1
      (blockIdempotent_primitive B).2.1 with hzero | hone
    · exact hzero
    · exact (hmem ((blockIdempotent_represents B φ).mpr hone)).elim

end

end Submission
