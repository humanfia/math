import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Products

namespace Submission
namespace SingularExcision
noncomputable section
open CategoryTheory CategoryTheory.Limits

universe v u w
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type w} (A B : ι → C) (f : ∀ i, A i ⟶ B i)
variable [HasCoproduct A] [HasCoproduct B]
variable [∀ i, HasCokernel (f i)] [HasCoproduct fun i => cokernel (f i)]

noncomputable def coproductMap : (∐ A) ⟶ (∐ B) :=
  Limits.Sigma.desc fun i => f i ≫ Limits.Sigma.ι B i

omit [HasZeroMorphisms C] [∀ i, HasCokernel (f i)]
  [HasCoproduct fun i => cokernel (f i)] in
@[reassoc]
lemma ι_coproductMap (i : ι) :
    Limits.Sigma.ι A i ≫ coproductMap A B f =
      f i ≫ Limits.Sigma.ι B i := by
  apply Limits.Sigma.ι_desc

noncomputable def coproductCokernelProjection :
    (∐ B) ⟶ ∐ fun i => cokernel (f i) :=
  Limits.Sigma.desc fun i =>
    cokernel.π (f i) ≫ Limits.Sigma.ι (fun i => cokernel (f i)) i

omit [HasCoproduct A] in
@[reassoc]
lemma ι_coproductCokernelProjection (i : ι) :
    Limits.Sigma.ι B i ≫ coproductCokernelProjection A B f =
      cokernel.π (f i) ≫ Limits.Sigma.ι (fun i => cokernel (f i)) i := by
  apply Limits.Sigma.ι_desc

lemma coproductMap_comp_coproductCokernelProjection :
    coproductMap A B f ≫ coproductCokernelProjection A B f = 0 := by
  apply Limits.Sigma.hom_ext
  intro i
  rw [← Category.assoc, ι_coproductMap, coproductCokernelProjection,
    Category.assoc, Limits.Sigma.ι_desc]
  simp

noncomputable def coproductCokernelCofork :
    CokernelCofork (coproductMap A B f) :=
  CokernelCofork.ofπ (coproductCokernelProjection A B f)
    (coproductMap_comp_coproductCokernelProjection A B f)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def coproductCokernelCoforkIsColimit :
    IsColimit (coproductCokernelCofork A B f) :=
  CokernelCofork.IsColimit.ofπ
    (coproductCokernelProjection A B f)
    (coproductMap_comp_coproductCokernelProjection A B f)
    (fun g hg => Limits.Sigma.desc fun i =>
      cokernel.desc (f i) (Limits.Sigma.ι B i ≫ g) (by
        rw [← Category.assoc, ← ι_coproductMap]
        simpa using congrArg (fun q => Limits.Sigma.ι A i ≫ q) hg))
    (by
      intro Z g hg
      apply Limits.Sigma.hom_ext
      intro i
      rw [← Category.assoc, ι_coproductCokernelProjection, Category.assoc,
        Limits.Sigma.ι_desc, cokernel.π_desc])
    (by
      intro Z g hg m hm
      apply Limits.Sigma.hom_ext
      intro i
      apply (cancel_epi (cokernel.π (f i))).1
      rw [Limits.Sigma.ι_desc, cokernel.π_desc]
      have hmi := congrArg (fun q => Limits.Sigma.ι B i ≫ q) hm
      rw [← Category.assoc, ι_coproductCokernelProjection] at hmi
      simpa only [Category.assoc] using hmi)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def cokernelCoproductIso [HasCokernel (coproductMap A B f)] :
    cokernel (coproductMap A B f) ≅ ∐ fun i => cokernel (f i) :=
  (cokernelIsCokernel (coproductMap A B f)).coconePointUniqueUpToIso
    (coproductCokernelCoforkIsColimit A B f)

end
end SingularExcision
end Submission
