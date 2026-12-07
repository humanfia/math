-- Adapted from: here:o028
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Submission.Lib.HS304SignatureAlgebra
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Cohomology detects maps between two literal single-degree derived objects. -/
theorem homology_map_injective_single (n : ℤ) {V W : C}
    (f g : (DerivedCategory.singleFunctor C n).obj V ⟶ (DerivedCategory.singleFunctor C n).obj W)
    (h : (DerivedCategory.homologyFunctor C n).map f = (DerivedCategory.homologyFunctor C n).map g) :
    f = g := by
  let S := DerivedCategory.singleFunctor C n
  let H := DerivedCategory.homologyFunctor C n
  let α := DerivedCategory.singleFunctorCompHomologyFunctorIso C n
  obtain ⟨f', rfl⟩ := S.map_surjective f
  obtain ⟨g', rfl⟩ := S.map_surjective g
  apply congrArg S.map
  apply (cancel_epi (α.hom.app V)).mp
  have hf := α.hom.naturality f'
  have hg := α.hom.naturality g'
  change H.map (S.map f') ≫ α.hom.app W = α.hom.app V ≫ f' at hf
  change H.map (S.map g') ≫ α.hom.app W = α.hom.app V ≫ g' at hg
  exact hf.symm.trans ((congrArg (fun z => z ≫ α.hom.app W) h).trans hg)

/-- Cohomology detects maps between actual objects concentrated in one degree. -/
theorem homology_map_injective_pure (n : ℤ) {X Y : DerivedCategory C}
    [X.IsGE n] [X.IsLE n] [Y.IsGE n] [Y.IsLE n] (f g : X ⟶ Y)
    (h : (DerivedCategory.homologyFunctor C n).map f = (DerivedCategory.homologyFunctor C n).map g) :
    f = g := by
  obtain ⟨V, ⟨eV⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  obtain ⟨W, ⟨eW⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y n
  have hh : (DerivedCategory.homologyFunctor C n).map (eV.inv ≫ f ≫ eW.hom) =
      (DerivedCategory.homologyFunctor C n).map (eV.inv ≫ g ≫ eW.hom) := by
    simp only [Functor.map_comp, h]
  have hg := homology_map_injective_single n (eV.inv ≫ f ≫ eW.hom) (eV.inv ≫ g ≫ eW.hom) hh
  apply (cancel_epi eV.inv).mp
  apply (cancel_mono eW.hom).mp
  simpa only [Category.assoc] using hg

end Submission.Lib.HS304SignatureAlgebra
