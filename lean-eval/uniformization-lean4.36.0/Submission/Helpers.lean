import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

namespace Submission.Helpers

theorem nontrivial_additive_abelianization_of_isFreeGroup
    (G : Type*) [Group G] [IsFreeGroup G] (hG : ¬ Subsingleton G) :
    ¬ Subsingleton (Additive (Group.Abelianization G)) := by
  intro hAb
  let e : G ≃* FreeGroup (IsFreeGroup.Generators G) := IsFreeGroup.toFreeGroup G
  let eAb : Additive (Group.Abelianization G) ≃+
      FreeAbelianGroup (IsFreeGroup.Generators G) :=
    MulEquiv.toAdditive e.abelianizationCongr
  have hFreeAb : Subsingleton (FreeAbelianGroup (IsFreeGroup.Generators G)) :=
    eAb.toEquiv.subsingleton_congr.mp hAb
  have hEmpty : IsEmpty (IsFreeGroup.Generators G) :=
    ⟨fun g => FreeAbelianGroup.of_ne_zero g (hFreeAb.elim _ _)⟩
  have hFree : Subsingleton (FreeGroup (IsFreeGroup.Generators G)) :=
    @Unique.instSubsingleton _ (@FreeGroup.instUniqueOfIsEmpty _ hEmpty)
  exact hG (e.toEquiv.subsingleton_congr.mpr hFree)

end Submission.Helpers
