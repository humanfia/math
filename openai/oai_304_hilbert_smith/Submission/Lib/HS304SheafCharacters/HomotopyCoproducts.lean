-- Adapted from: here:o004
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproducts in homotopy categories

Component homotopies assemble through the degreewise coproduct universal
property. Consequently passage to the homotopy category preserves coproducts.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [Preadditive C]
    {κ : Type*} {c : ComplexShape κ} {ι : Type*}
    (F : ι → HomologicalComplex C c) [HasCoproduct F]
    [∀ p : κ, PreservesColimit (Discrete.functor F) (HomologicalComplex.eval C c p)]

/-- Homotopies on the summands assemble to a homotopy from the coproduct. -/
def homotopy_from_coproduct {M : HomologicalComplex C c} (f g : (∐ F) ⟶ M)
    (h : ∀ i, Homotopy (Sigma.ι F i ≫ f) (Sigma.ι F i ≫ g)) : Homotopy f g := by
  let hc (p : κ) : IsColimit
      (Cofan.mk ((∐ F).X p) (fun i => (Sigma.ι F i).f p)) :=
    isColimitOfHasCoproductOfPreservesColimit (HomologicalComplex.eval C c p) F
  let H (p q : κ) : (∐ F).X p ⟶ M.X q :=
    (hc p).desc (Cofan.mk (M.X q) (fun i => (h i).hom p q))
  have hH (i : ι) (p q : κ) : (Sigma.ι F i).f p ≫ H p q = (h i).hom p q :=
    (hc p).fac _ ⟨i⟩
  refine { hom := H, zero := ?_, comm := ?_ }
  · intro p q hpq
    apply (hc p).hom_ext
    intro ⟨i⟩
    simpa only [Cofan.mk_ι_app, comp_zero, hH] using (h i).zero p q hpq
  · intro p
    apply (hc p).hom_ext
    intro ⟨i⟩
    have hd : (Sigma.ι F i).f p ≫ dNext p H = dNext p (h i).hom := by
      rw [← dNext_comp_left]
      congr 1
      funext p q
      exact hH i p q
    have hp : (Sigma.ι F i).f p ≫ prevD p H = prevD p (h i).hom := by
      rw [← prevD_comp_left]
      congr 1
      funext p q
      exact hH i p q
    simpa only [Cofan.mk_ι_app, Preadditive.comp_add, hd, hp,
      ← HomologicalComplex.comp_f] using (h i).comm p

/-- The degreewise coproduct is still a coproduct after passing to
homotopy classes of morphisms. -/
def homotopy_coproduct_isColimit :
    IsColimit (Cofan.mk ((HomotopyCategory.quotient C c).obj (∐ F))
      (fun i => (HomotopyCategory.quotient C c).map (Sigma.ι F i))) := by
  let Q := HomotopyCategory.quotient C c
  refine Cofan.IsColimit.mk _
    (fun s => Q.map (Sigma.desc (fun i => Q.preimage (s.ι.app ⟨i⟩)))) ?_ ?_
  · intro s i
    change Q.map (Sigma.ι F i) ≫ Q.map
      (Sigma.desc (fun i => Q.preimage (s.ι.app ⟨i⟩))) = s.ι.app ⟨i⟩
    rw [← Q.map_comp, Sigma.ι_comp_desc, Q.map_preimage]
  · intro s m hm
    change ∀ i : ι, Q.map (Sigma.ι F i) ≫ m = s.ι.app ⟨i⟩ at hm
    let f : (∐ F) ⟶ s.pt.as := Q.preimage m
    let g : (∐ F) ⟶ s.pt.as := Sigma.desc (fun i => Q.preimage (s.ι.app ⟨i⟩))
    have hmap (i : ι) : Q.map (Sigma.ι F i ≫ f) = Q.map (Sigma.ι F i ≫ g) := by
      simp only [Functor.map_comp, f, Q.map_preimage, g, Sigma.ι_comp_desc]
      exact hm i
    have hfg := homotopy_from_coproduct F f g
      (fun i => HomotopyCategory.homotopyOfEq _ _ (hmap i))
    have heq := HomotopyCategory.eq_of_homotopy f g hfg
    change Q.map f = Q.map g at heq
    simpa only [f, g, Q.map_preimage] using heq

/-- Passage to the homotopy category preserves coproducts. -/
theorem homotopy_quotient_preservesCoproduct :
    PreservesColimit (Discrete.functor F) (HomotopyCategory.quotient C c) := by
  apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct F)
  exact (isColimitMapCoconeCofanMkEquiv _ F (Sigma.ι F)).symm
    (homotopy_coproduct_isColimit F)

end

end Submission.Lib.HS304SheafCharacters
