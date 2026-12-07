-- Adapted from: here:o008
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe w v u t

namespace Submission.Lib.HomotopyCoproducts

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type t} {c : ComplexShape ι} {J : Type w} [HasCoproductsOfShape J C]

/-- Homotopies defined on the summands assemble to a homotopy on their coproduct. -/
def coproductHomotopy (K : J → HomologicalComplex C c) (L : HomologicalComplex C c)
    (f g : (∐ K) ⟶ L) (h : ∀ j, Homotopy (Limits.Sigma.ι K j ≫ f) (Limits.Sigma.ι K j ≫ g)) :
    Homotopy f g := by
  let hc (i : ι) : IsColimit (Cofan.mk ((∐ K).X i) (fun j => (Limits.Sigma.ι K j).f i)) :=
    (Cofan.isColimitMapCoconeEquiv (HomologicalComplex.eval C c i) K (colimit.cocone _))
      (isColimitOfPreserves _ (colimit.isColimit _))
  let H (i i' : ι) : (∐ K).X i ⟶ L.X i' :=
    (hc i).desc (Cofan.mk _ (fun j => (h j).hom i i'))
  have hH (j : J) (i i' : ι) : (Limits.Sigma.ι K j).f i ≫ H i i' = (h j).hom i i' :=
    (hc i).fac _ ⟨j⟩
  refine ⟨H, ?_, ?_⟩
  · intro i i' hi
    apply (hc i).hom_ext
    rintro ⟨j⟩
    change (Limits.Sigma.ι K j).f i ≫ H i i' = _
    rw [hH, (h j).zero i i' hi, comp_zero]
  · intro i
    apply (hc i).hom_ext
    rintro ⟨j⟩
    change (Limits.Sigma.ι K j).f i ≫ f.f i = _
    change _ = (Limits.Sigma.ι K j).f i ≫
      ((∐ K).d i (c.next i) ≫ H (c.next i) i +
        H i (c.prev i) ≫ L.d (c.prev i) i + g.f i)
    rw [Preadditive.comp_add, Preadditive.comp_add,
      (Limits.Sigma.ι K j).comm_assoc, hH,
      ← assoc ((Limits.Sigma.ι K j).f i) (H i (c.prev i)), hH]
    exact (h j).comm i


/-- The quotient by homotopy preserves coproducts. -/
def homotopyQuotientCoproductIsColimit (K : J → HomologicalComplex C c) :
    IsColimit (Cofan.mk ((HomotopyCategory.quotient C c).obj (∐ K))
      (fun j => (HomotopyCategory.quotient C c).map (Limits.Sigma.ι K j))) := by
  let q := HomotopyCategory.quotient C c
  let desc := fun s : Cofan (fun j => q.obj (K j)) =>
    q.map (Limits.Sigma.desc (fun j => (s.inj j).out))
  have fac (s : Cofan (fun j => q.obj (K j))) (j : J) :
      q.map (Limits.Sigma.ι K j) ≫ desc s = s.inj j := by
    dsimp [desc, q]
    rw [← Functor.map_comp, Limits.Sigma.ι_desc, HomotopyCategory.quotient_map_out]
  refine Cofan.IsColimit.mk _ desc fac ?_
  intro s m hm
  have h (j : J) : q.map (Limits.Sigma.ι K j ≫ m.out) =
      q.map (Limits.Sigma.ι K j ≫ (desc s).out) := by
    simp only [q, Functor.map_comp, HomotopyCategory.quotient_map_out]
    exact (hm j).trans (fac s j).symm
  have H := coproductHomotopy K _ m.out (desc s).out
    (fun j => HomotopyCategory.homotopyOfEq _ _ (h j))
  simpa [q] using HomotopyCategory.eq_of_homotopy _ _ H

lemma homotopyQuotient_preservesCoproducts :
    PreservesColimitsOfShape (Discrete J) (HomotopyCategory.quotient C c) := by
  have (K : J → HomologicalComplex C c) :
      PreservesColimit (Discrete.functor K) (HomotopyCategory.quotient C c) :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit _) <|
      (Cofan.isColimitMapCoconeEquiv _ K (colimit.cocone _)).symm
        (homotopyQuotientCoproductIsColimit K)
  exact preservesColimitsOfShape_of_discrete _

end Submission.Lib.HomotopyCoproducts
