-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.Limits

/-!
# Sections and flasqueness of products of module sheaves

Taking sections preserves products. The resulting concrete product
coordinates show that a product of flasque sheaves is flasque.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}} {ι : Type}
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X)

/-- The sections of the categorical sheaf product are the product of the section modules. -/
def sheafProductSectionsIso (U : Opens X) :
    (∏ᶜ F).obj.obj (op U) ≅ ModuleCat.of K (∀ i, (F i).obj.obj (op U)) := by
  let E : TopCat.Sheaf (ModuleCat.{0} K) X ⥤ ModuleCat.{0} K :=
    sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K) ⋙
      (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op U)
  have : PreservesLimit (Discrete.functor F) E := by
    have hL : PreservesLimitsOfShape (Discrete ι)
        (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)) := by
      infer_instance
    have hR : PreservesLimitsOfShape (Discrete ι)
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op U)) := by
      infer_instance
    have : PreservesLimit (Discrete.functor F)
        (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)) := hL.preservesLimit
    have : PreservesLimit (Discrete.functor F ⋙
        sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K))
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op U)) := hR.preservesLimit
    exact comp_preservesLimit _ _
  exact PreservesProduct.iso E F ≪≫ ModuleCat.piIsoPi (fun i => E.obj (F i))

@[reassoc (attr := simp)]
theorem sheafProductSectionsIso_hom_proj (U : Opens X) (i : ι) :
    (sheafProductSectionsIso F U).hom ≫
      ModuleCat.ofHom (LinearMap.proj i : (∀ i, (F i).obj.obj (op U)) →ₗ[K]
        (F i).obj.obj (op U)) = (Pi.π F i).hom.app (op U) := by
  simp [sheafProductSectionsIso, PreservesProduct.iso_hom]
  exact piComparison_comp_π _ _ _

/-- Product sections have the expected coordinate formula. -/
theorem sheafProductSectionsIso_apply (U : Opens X) (s : (∏ᶜ F).obj.obj (op U)) (i : ι) :
    (sheafProductSectionsIso F U).hom s i = (Pi.π F i).hom.app (op U) s := by
  exact congrArg (fun f => f s) (sheafProductSectionsIso_hom_proj F U i)

/-- The inverse section-product comparison realizes all supplied coordinates. -/
theorem sheafProductSectionsIso_inv_π (U : Opens X)
    (s : ∀ i, (F i).obj.obj (op U)) (i : ι) :
    (Pi.π F i).hom.app (op U) ((sheafProductSectionsIso F U).inv s) = s i := by
  rw [← sheafProductSectionsIso_apply]
  exact congrArg (fun f => f s i) (sheafProductSectionsIso F U).inv_hom_id

/-- Products of flasque module sheaves are flasque. -/
theorem sheafProduct_isFlasque (hF : ∀ i, TopCat.Sheaf.IsFlasque (F i)) :
    TopCat.Sheaf.IsFlasque (∏ᶜ F) where
  epi {U V} j := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    have := hF
    choose a ha using fun i =>
      (ModuleCat.epi_iff_surjective ((F i).obj.map j)).mp inferInstance
        ((Pi.π F i).hom.app V s)
    let u := (sheafProductSectionsIso F U.unop).inv a
    refine ⟨u, ?_⟩
    have hinj : Function.Injective (sheafProductSectionsIso F V.unop).hom :=
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
    apply hinj
    funext i
    rw [sheafProductSectionsIso_apply, sheafProductSectionsIso_apply]
    have hnat := congrArg (fun f => f u) ((Pi.π F i).hom.naturality j)
    change (Pi.π F i).hom.app V ((∏ᶜ F).obj.map j u) =
      (F i).obj.map j ((Pi.π F i).hom.app U u) at hnat
    rw [hnat]
    change (F i).obj.map j ((Pi.π F i).hom.app U
      ((sheafProductSectionsIso F U.unop).inv a)) = _
    rw [sheafProductSectionsIso_inv_π]
    exact ha i

end

end Submission.Lib.HS304SheafCharacters
