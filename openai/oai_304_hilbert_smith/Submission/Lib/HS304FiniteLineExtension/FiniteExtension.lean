-- Adapted from: here:o208
-- Session x0748, commit d72a096; original proof developed in this LOT tree.
import Mathlib
import Submission.Lib.HS304CompactSourceFunctors.PositiveLine
import Submission.Lib.HS304CategoricalForms.RestrictedDuality
import Submission.Lib.HS304FiniteLineExtension.LinearOpposite

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Natural comparisons of real-linear additive finite-coefficient functors are
uniquely determined by their component on the actual real line. -/

namespace Submission.Lib.HS304FiniteLineExtension
open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
noncomputable section

local instance finiteExtensionOppositeLinear : Linear ℝ (FGModuleCat.{0} ℝ)ᵒᵖ := oppositeLinear ℝ

abbrev finiteBasis (V : FGModuleCat.{0} ℝ) := Module.finBasis ℝ V

def vectorMap (V : FGModuleCat.{0} ℝ) (v : V) : realLine ⟶ V :=
 FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V v)

def coordinateMap (V : FGModuleCat.{0} ℝ) (i : Fin (Module.finrank ℝ V)) : V ⟶ realLine :=
 FGModuleCat.ofHom ((finiteBasis V).coord i)

def finiteHomLinear (V W : FGModuleCat.{0} ℝ) : (V ⟶ W) →ₗ[ℝ] (V →ₗ[ℝ] W) where
 toFun f := f.hom.hom
 map_add' _ _ := rfl
 map_smul' _ _ := rfl

theorem vectorMap_coordinate (V : FGModuleCat.{0} ℝ) (v : V)
 (i : Fin (Module.finrank ℝ V)) :
 vectorMap V v ≫ coordinateMap V i = ((finiteBasis V).repr v i) • 𝟙 realLine := by
 apply FGModuleCat.hom_ext
 apply LinearMap.ext
 intro r
 change (finiteBasis V).coord i (r • v) = ((finiteBasis V).repr v i) * r
 rw [map_smul, Module.Basis.coord_apply]
 exact mul_comm _ _

theorem coordinate_vector_sum (V : FGModuleCat.{0} ℝ) :
 ∑ i, coordinateMap V i ≫ vectorMap V (finiteBasis V i) = 𝟙 V := by
 apply FGModuleCat.hom_ext
 rw [show (∑ i, coordinateMap V i ≫ vectorMap V (finiteBasis V i)).hom.hom =
   ∑ i, (coordinateMap V i ≫ vectorMap V (finiteBasis V i)).hom.hom from
   map_sum (finiteHomLinear V V) _ _]
 apply LinearMap.ext
 intro v
 simp only [LinearMap.sum_apply]
 change (∑ i, ((finiteBasis V).repr v i) • finiteBasis V i) = v
 exact (finiteBasis V).sum_repr v

theorem vector_sum (V : FGModuleCat.{0} ℝ) (v : V) :
 ∑ i, ((finiteBasis V).repr v i) • vectorMap V (finiteBasis V i) = vectorMap V v := by
 apply FGModuleCat.hom_ext
 rw [show (∑ i, ((finiteBasis V).repr v i) • vectorMap V (finiteBasis V i)).hom.hom =
   ∑ i, (((finiteBasis V).repr v i) • vectorMap V (finiteBasis V i)).hom.hom from
   map_sum (finiteHomLinear realLine V) _ _]
 apply LinearMap.ext
 intro r
 simp only [LinearMap.sum_apply]
 change (∑ i, (finiteBasis V).repr v i • (r • finiteBasis V i)) = r • v
 conv_rhs => rw [← (finiteBasis V).sum_repr v, Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 exact smul_comm _ _ _

theorem vectorMap_comp {V W : FGModuleCat.{0} ℝ} (v : V) (f : V ⟶ W) :
 vectorMap V v ≫ f = vectorMap W (f.hom.hom v) := by
 apply FGModuleCat.hom_ext
 apply LinearMap.ext
 intro r
 exact f.hom.hom.map_smul r v

theorem vectorMap_one : vectorMap realLine (1 : ℝ) = 𝟙 realLine := by
 apply FGModuleCat.hom_ext
 apply LinearMap.ext
 intro r
 change r * 1 = r
 exact mul_one r

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C]
 (F G : FGModuleCat.{0} ℝ ⥤ C) [F.Additive] [G.Additive] [F.Linear ℝ] [G.Linear ℝ]

def finiteExtensionApp (a : F.obj realLine ⟶ G.obj realLine) (V : FGModuleCat.{0} ℝ) :
 F.obj V ⟶ G.obj V :=
 ∑ i, F.map (coordinateMap V i) ≫ a ≫ G.map (vectorMap V (finiteBasis V i))

theorem finiteExtensionApp_vector (a : F.obj realLine ⟶ G.obj realLine)
 (V : FGModuleCat.{0} ℝ) (v : V) :
 F.map (vectorMap V v) ≫ finiteExtensionApp F G a V = a ≫ G.map (vectorMap V v) := by
 calc
  _ = ∑ i, F.map (vectorMap V v ≫ coordinateMap V i) ≫ a ≫
       G.map (vectorMap V (finiteBasis V i)) := by
    simp only [finiteExtensionApp, Preadditive.comp_sum, F.map_comp, Category.assoc]
  _ = ∑ i, ((finiteBasis V).repr v i) •
      (a ≫ G.map (vectorMap V (finiteBasis V i))) := by
    simp only [vectorMap_coordinate, F.map_smul, F.map_id,
      Linear.smul_comp, Category.id_comp]
  _ = a ≫ G.map (∑ i, ((finiteBasis V).repr v i) •
      vectorMap V (finiteBasis V i)) := by
    simp only [G.map_sum, G.map_smul, Preadditive.comp_sum, Linear.comp_smul]
  _ = _ := by rw [vector_sum]

theorem finiteFunctor_hom_ext {V : FGModuleCat.{0} ℝ} {Z : C}
 {f g : F.obj V ⟶ Z}
 (h : ∀ v : V, F.map (vectorMap V v) ≫ f = F.map (vectorMap V v) ≫ g) : f = g := by
 have hid : ∑ i, F.map (coordinateMap V i) ≫ F.map (vectorMap V (finiteBasis V i)) =
     𝟙 (F.obj V) := by
   simp only [← F.map_comp, ← F.map_sum, coordinate_vector_sum, F.map_id]
 calc
  f = (∑ i, F.map (coordinateMap V i) ≫ F.map (vectorMap V (finiteBasis V i))) ≫ f := by
    rw [hid, Category.id_comp]
  _ = (∑ i, F.map (coordinateMap V i) ≫ F.map (vectorMap V (finiteBasis V i))) ≫ g := by
    simp only [Preadditive.sum_comp, Category.assoc, h]
  _ = g := by rw [hid, Category.id_comp]

def finiteExtension (a : F.obj realLine ⟶ G.obj realLine) : F ⟶ G where
 app := finiteExtensionApp F G a
 naturality V W f := by
  apply finiteFunctor_hom_ext F
  intro v
  calc
   _ = F.map (vectorMap W (f.hom.hom v)) ≫ finiteExtensionApp F G a W := by
     rw [← Category.assoc, ← F.map_comp, vectorMap_comp]
   _ = a ≫ G.map (vectorMap W (f.hom.hom v)) := finiteExtensionApp_vector F G a W _
   _ = a ≫ G.map (vectorMap V v) ≫ G.map f := by
     rw [← G.map_comp, vectorMap_comp]
   _ = _ := by
     simpa only [Category.assoc] using congrArg (fun z => z ≫ G.map f)
       (finiteExtensionApp_vector F G a V v).symm

theorem finiteExtension_app_realLine (a : F.obj realLine ⟶ G.obj realLine) :
 (finiteExtension F G a).app realLine = a := by
 have h := finiteExtensionApp_vector F G a realLine (1 : ℝ)
 rw [vectorMap_one, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h
 exact h

theorem finiteNatTrans_ext (η θ : F ⟶ G) (h : η.app realLine = θ.app realLine) : η = θ := by
 apply NatTrans.ext
 funext V
 apply finiteFunctor_hom_ext F
 intro v
 rw [η.naturality, θ.naturality, h]

def finiteIsoExtension (e : F.obj realLine ≅ G.obj realLine) : F ≅ G where
 hom := finiteExtension F G e.hom
 inv := finiteExtension G F e.inv
 hom_inv_id := by
   apply finiteNatTrans_ext F F
   change (finiteExtension F G e.hom).app realLine ≫
     (finiteExtension G F e.inv).app realLine = 𝟙 _
   rw [finiteExtension_app_realLine, finiteExtension_app_realLine, e.hom_inv_id]
 inv_hom_id := by
   apply finiteNatTrans_ext G G
   change (finiteExtension G F e.inv).app realLine ≫
     (finiteExtension F G e.hom).app realLine = 𝟙 _
   rw [finiteExtension_app_realLine, finiteExtension_app_realLine, e.inv_hom_id]

theorem finiteIsoExtension_app_realLine (e : F.obj realLine ≅ G.obj realLine) :
 (finiteIsoExtension F G e).app realLine = e := by
 apply Iso.ext
 exact finiteExtension_app_realLine F G e.hom


local instance finiteVectorDual_additive : finiteVectorDual.Additive where
 map_add {V W} f g := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact φ.map_add _ _

local instance finiteVectorDual_linear : finiteVectorDual.Linear ℝ where
 map_smul f r := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact φ.map_smul r _

local instance finiteVectorDual_rightOp_linear : finiteVectorDual.rightOp.Linear ℝ where
 map_smul f r := by
  apply Quiver.Hom.unop_inj
  change finiteVectorDual.map (r • f.op) = r • finiteVectorDual.map f.op
  exact finiteVectorDual.map_smul r f.op

local instance finiteVectorDual_equivalence : finiteVectorDual.IsEquivalence := by
 exact Submission.Lib.HS304CategoricalForms.Duality.functor_isEquivalence
   Submission.Lib.HS304CompactSourceFunctors.finiteCoefficientDuality

section Opposite

variable (H K : (FGModuleCat.{0} ℝ)ᵒᵖ ⥤ C)
 [H.Additive] [K.Additive] [H.Linear ℝ] [K.Linear ℝ]

theorem finiteOppositeNatTrans_ext (η θ : H ⟶ K)
 (h : η.app (Opposite.op realLine) = θ.app (Opposite.op realLine)) : η = θ := by
  let P := finiteVectorDual.rightOp
  letI : P.IsEquivalence := inferInstanceAs finiteVectorDual.rightOp.IsEquivalence
  apply ((Functor.whiskeringLeft _ _ C).obj P).map_injective
  apply finiteNatTrans_ext (P ⋙ H) (P ⋙ K)
  let e := Submission.Lib.HS304CompactSourceFunctors.realLinePairingIso.op
  apply (cancel_mono (K.map e.hom)).mp
  change η.app (Opposite.op (finiteVectorDual.obj (Opposite.op realLine))) ≫ K.map e.hom =
    θ.app (Opposite.op (finiteVectorDual.obj (Opposite.op realLine))) ≫ K.map e.hom
  rw [← η.naturality e.hom, ← θ.naturality e.hom, h]

def finiteOppositeIsoExtension
 (e : H.obj (Opposite.op realLine) ≅ K.obj (Opposite.op realLine)) : H ≅ K := by
  let P := finiteVectorDual.rightOp
  letI : P.IsEquivalence := inferInstanceAs finiteVectorDual.rightOp.IsEquivalence
  let c := Submission.Lib.HS304CompactSourceFunctors.realLinePairingIso.op
  exact ((Functor.whiskeringLeft _ _ C).obj P).preimageIso
    (finiteIsoExtension (P ⋙ H) (P ⋙ K) (H.mapIso c ≪≫ e ≪≫ K.mapIso c.symm))


theorem finiteOppositeIsoExtension_app_realLine
 (e : H.obj (Opposite.op realLine) ≅ K.obj (Opposite.op realLine)) :
 (finiteOppositeIsoExtension H K e).app (Opposite.op realLine) = e := by
  let P := finiteVectorDual.rightOp
  letI : P.IsEquivalence := inferInstanceAs finiteVectorDual.rightOp.IsEquivalence
  let W := (Functor.whiskeringLeft _ _ C).obj P
  let c := Submission.Lib.HS304CompactSourceFunctors.realLinePairingIso.op
  let a := H.mapIso c ≪≫ e ≪≫ K.mapIso c.symm
  let A := finiteIsoExtension (P ⋙ H) (P ⋙ K) a
  let η := finiteOppositeIsoExtension H K e
  have hdual : (η.app (P.obj realLine)).hom = a.hom := by
    change (W.map (W.preimage A.hom)).app realLine = a.hom
    rw [W.map_preimage]
    exact congrArg Iso.hom (finiteIsoExtension_app_realLine (P ⋙ H) (P ⋙ K) a)
  change η.hom.app (Opposite.op (finiteVectorDual.obj (Opposite.op realLine))) = a.hom at hdual
  apply Iso.ext
  change η.hom.app (Opposite.op realLine) = e.hom
  apply (cancel_epi (H.map c.hom)).mp
  rw [η.hom.naturality c.hom, hdual]
  dsimp [a]
  simp only [Category.assoc, ← K.map_comp, c.inv_hom_id, K.map_id, Category.comp_id]

end Opposite

end
end Submission.Lib.HS304FiniteLineExtension
