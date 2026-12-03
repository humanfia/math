-- Adapted from: here:o004
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Lift only the specified coproduct into a full subcategory when its
actual ambient coproduct object already belongs to that subcategory. -/

namespace Submission.Lib.HS304CategoricalForms.FullSubcategoryCoproduct

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)
  {ι : Type w} (E : ι → P.FullSubcategory)
  (c : Cofan (fun i => (E i).obj)) (hp : P c.pt)

/-- This cofan has the same actual object and coprojections as the ambient one. -/
def lift : Cofan E :=
  Cofan.mk ⟨c.pt, hp⟩ (fun i => ObjectProperty.homMk (c.inj i))

/-- Fullness gives the same universal property inside the subcategory. -/
def isColimit (hc : IsColimit c) : IsColimit (lift P E c hp) := by
  refine Cofan.IsColimit.mk _
    (fun s => ObjectProperty.homMk (hc.desc (Cofan.mk s.pt.obj (fun i => (s.inj i).hom))))
    (fun s i => ?_) (fun s m hm => ?_)
  · apply P.ι.map_injective
    exact hc.fac _ ⟨i⟩
  · apply P.ι.map_injective
    apply hc.uniq (Cofan.mk s.pt.obj (fun i => (s.inj i).hom))
    rintro ⟨i⟩
    exact congrArg (fun z => z.hom) (hm i)

variable [HasCoproduct (fun i => (E i).obj)]

/-- A local HasCoproduct witness; arbitrary coproduct closure of P is not needed. -/
theorem hasCoproduct (hp : P (∐ fun i => (E i).obj)) : HasCoproduct E :=
  ⟨⟨lift P E (Cofan.mk _ (Sigma.ι _)) hp,
    isColimit P E _ hp (coproductIsCoproduct (fun i => (E i).obj))⟩⟩

end Submission.Lib.HS304CategoricalForms.FullSubcategoryCoproduct
