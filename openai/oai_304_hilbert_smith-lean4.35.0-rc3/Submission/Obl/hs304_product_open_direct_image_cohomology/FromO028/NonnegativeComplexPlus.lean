-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/NonnegativeComplexPlus.lean.
-- Original provenance comments are retained below.
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Extension of the specified nonnegative complexes to bounded-below complexes. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- Extend a nonnegative cochain complex by zero in negative degrees. -/
def nonnegativeComplexPlus : CochainComplex C ℕ ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ ((ComplexShape.embeddingUpIntGE 0).extendFunctor C)
    (fun L => ⟨0, show CochainComplex.IsStrictlyGE
      (L.extend (ComplexShape.embeddingUpIntGE 0)) 0
      from inferInstance⟩)

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)
    (e : c.Embedding c')

private def mapExtendOptionIso : ∀ a : Option ι,
    F.obj (HomologicalComplex.extend.X K a) ≅
      HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) a
  | none => F.mapZeroObject
  | some _ => Iso.refl _

private theorem mapExtendOptionIso_comm (a b : Option ι) :
    (mapExtendOptionIso F K a).hom ≫
        HomologicalComplex.extend.d ((F.mapHomologicalComplex c).obj K) a b =
      F.map (HomologicalComplex.extend.d K a b) ≫ (mapExtendOptionIso F K b).hom := by
  cases a <;> cases b <;> simp [mapExtendOptionIso, HomologicalComplex.extend.d]

/-- The component comparison for mapping an extension by zero. -/
def mapExtendXIso (i : ι') :
    F.obj ((K.extend e).X i) ≅ (((F.mapHomologicalComplex c).obj K).extend e).X i :=
  mapExtendOptionIso F K (e.r i)

/-- Mapping a complex and extending by zero commute by the canonical zero-object map. -/
def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e := by
  refine HomologicalComplex.Hom.isoOfComponents (mapExtendXIso F K e) ?_
  intro i j _
  exact mapExtendOptionIso_comm F K (e.r i) (e.r j)

private theorem mapExtendOptionIso_map {L : HomologicalComplex C c}
    (φ : K ⟶ L) (a : Option ι) :
    F.map (HomologicalComplex.extend.mapX φ a) ≫ (mapExtendOptionIso F L a).hom =
      (mapExtendOptionIso F K a).hom ≫
        HomologicalComplex.extend.mapX ((F.mapHomologicalComplex c).map φ) a := by
  cases a <;> simp [mapExtendOptionIso, HomologicalComplex.extend.mapX]

/-- The canonical extension comparison respects the specified cochain maps. -/
theorem mapExtendIso_naturality {L : HomologicalComplex C c} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e) ≫
        (mapExtendIso F L e).hom =
      (mapExtendIso F K e).hom ≫
        HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact mapExtendOptionIso_map F K φ (e.r i)

/-- The same normalized comparison as an isomorphism of arrows. -/
def mapExtendArrowIso {L : HomologicalComplex C c} (φ : K ⟶ L) :
    Arrow.mk ((F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e)) ≅
      Arrow.mk (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e) :=
  Arrow.isoMk (mapExtendIso F K e) (mapExtendIso F L e)
    (mapExtendIso_naturality F K e φ).symm

/-- The same comparison, inside the actual bounded-below category. -/
def mapNonnegativeComplexPlusIso (L : CochainComplex C ℕ) :
    F.mapCochainComplexPlus.obj (nonnegativeComplexPlus.obj L) ≅
      nonnegativeComplexPlus.obj ((F.mapHomologicalComplex (.up ℕ)).obj L) :=
  (CochainComplex.Plus.ι D).preimageIso
    (mapExtendIso F L (ComplexShape.embeddingUpIntGE 0))

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
