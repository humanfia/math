-- Adapted from: here:o004
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Shift compatibility of the canonical comparisons between adjunctions. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
    {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    {F F' : C ⥤ D} {G G' : D ⥤ C}
    [F.CommShift A] [F'.CommShift A] [G.CommShift A] [G'.CommShift A]

/-- Transporting an adjunction through a shift-compatible right comparison
preserves compatibility of the actual unit and counit. -/
theorem adjunctionOfNatIsoRight_commShift (adj : F ⊣ G) [adj.CommShift A]
    (e : G ≅ G') [NatTrans.CommShift e.hom A] :
    (adj.ofNatIsoRight e).CommShift A := by
  refine Adjunction.CommShift.mk' _ _ ?_
  change NatTrans.CommShift (adj.unit ≫ whiskerLeft F e.hom) A
  infer_instance

/-- The canonical comparison of two left adjoints is the mate of the unit. -/
theorem leftAdjointUniq_hom_factors (adj : F ⊣ G) (adj' : F' ⊣ G) :
    (Adjunction.leftAdjointUniq adj adj').hom =
      F.leftUnitor.inv ≫ whiskerRight adj'.unit F ≫
        (Functor.associator _ _ _).hom ≫ whiskerLeft F' adj.counit ≫
          F'.rightUnitor.hom := by
  apply NatTrans.ext
  funext X
  apply (adj.homEquiv X _).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  simp [← adj.homEquiv_counit]

/-- Uniqueness of left adjoints respects their existing shift structures. -/
theorem leftAdjointUniq_commShift (adj : F ⊣ G) (adj' : F' ⊣ G)
    [adj.CommShift A] [adj'.CommShift A] :
    NatTrans.CommShift (Adjunction.leftAdjointUniq adj adj').hom A := by
  rw [leftAdjointUniq_hom_factors]
  infer_instance

end

end Submission.Lib.HS304ProperSheaves
