-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/ConeDuality.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]

/-- A symmetric morphism supplies the cone-duality comparison, including
its full connecting square. This is the comparison needed by doubled gluing. -/
theorem exists_cone_duality_iso (D : Duality C) (hD : D.IsExact)
    {N A : C} (n : N ⟶ A) (p : A ⟶ D.obj A)
    (v : D.obj A ⟶ N⟦(1 : ℤ)⟧)
    (hp : p = (D.eta A).hom ≫ D.map p)
    (hT : Triangle.mk n p v ∈ distTriang C) :
    ∃ χ : N⟦(1 : ℤ)⟧ ≅ D.obj N,
      v ≫ χ.hom = D.map n ∧
      -(shiftFunctor C (1 : ℤ)).map n ≫ (shiftFunctor C (1 : ℤ)).map (D.eta A).hom =
        χ.hom ≫ (D.dualTriangle (Triangle.mk n p v)).mor₃ := by
  let T := Triangle.mk n p v
  obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism
    T.rotate (D.dualTriangle T) (rot_of_distTriang T hT) (hD.1 T hT)
    (D.eta A).hom (𝟙 _) (by
      change p ≫ 𝟙 _ = (D.eta A).hom ≫ D.map p
      simpa only [Category.comp_id] using hp)
  let φ : T.rotate ⟶ D.dualTriangle T :=
    { hom₁ := (D.eta A).hom
      hom₂ := 𝟙 _
      hom₃ := c
      comm₁ := by
        change p ≫ 𝟙 _ = (D.eta A).hom ≫ D.map p
        simpa only [Category.comp_id] using hp
      comm₂ := hc₂
      comm₃ := hc₃ }
  haveI : IsIso c := isIso₃_of_isIso₁₂ φ (rot_of_distTriang T hT) (hD.1 T hT)
    (by change IsIso (D.eta A).hom; infer_instance)
    (by change IsIso (𝟙 _); infer_instance)
  refine ⟨asIso c, ?_, ?_⟩
  · change v ≫ c = D.map n
    change v ≫ c = 𝟙 _ ≫ D.map n at hc₂
    simpa only [Category.id_comp] using hc₂
  · change -(shiftFunctor C (1 : ℤ)).map n ≫
        (shiftFunctor C (1 : ℤ)).map (D.eta A).hom =
      c ≫ (D.dualTriangle (Triangle.mk n p v)).mor₃
    simpa [T, Triangle.rotate, Triangle.mk, Functor.map_neg] using hc₃

end Submission.Obl.hs304_test_witt_localization.Surjectivity
