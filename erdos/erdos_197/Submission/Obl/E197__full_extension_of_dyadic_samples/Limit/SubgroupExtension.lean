module

public import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.Category.Grp.Injective

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Algebra/Group/Subgroup/Extension.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

namespace AddSubgroup

open _root_.AddSubgroup

theorem exists_addMonoidHom_extension_eq_zero {Group Target : Type*} [AddCommGroup Group]
    [AddCommGroup Target] [DivisibleBy Target ℤ] (domain fixed : AddSubgroup Group)
    (hom : domain →+ Target)
    (hzero : ∀ element : domain, (element : Group) ∈ fixed → hom element = 0) :
    ∃ extend : Group →+ Target, (∀ element : domain, extend element = hom element) ∧
      (∀ element ∈ fixed, extend element = 0) := by
  let add : domain × fixed →+ Group := domain.subtype.coprod fixed.subtype
  let first : domain × fixed →+ Target := hom.comp (AddMonoidHom.fst domain fixed)
  have hker : add.rangeRestrict.ker ≤ first.ker := by
    rintro ⟨element, other⟩ hmem
    have heq : (element : Group) + (other : Group) = 0 :=
      congrArg Subtype.val (AddMonoidHom.mem_ker.mp hmem)
    exact hzero element (eq_neg_of_add_eq_zero_left heq ▸ fixed.neg_mem other.property)
  let factor := add.rangeRestrict.liftOfSurjective add.rangeRestrict_surjective ⟨first, hker⟩
  have hfactor (pair : domain × fixed) : factor (add.rangeRestrict pair) = first pair :=
    add.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ _
  obtain ⟨extend, hextend⟩ := (Module.Baer.of_divisible Target).extension_property_addMonoidHom
    add.range.subtype Subtype.val_injective factor
  have hpair (pair : domain × fixed) : extend (add pair) = first pair :=
    (DFunLike.congr_fun hextend (add.rangeRestrict pair)).trans (hfactor pair)
  exact ⟨extend, fun element ↦ by simpa [add, first] using hpair (element, 0),
    fun element hmem ↦ by simpa [add, first] using hpair (0, ⟨element, hmem⟩)⟩

end AddSubgroup

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
