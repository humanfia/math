import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveLocalCategory
import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFunctor
import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveExact
import Submission.Lib.HS304SemialgebraicWitt.ExactFunctor

/-! The specified duality, evaluation, scalars and exactness on the actual
flattened ambient local category. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304CategoricalForms.Biduality
noncomputable section

local instance flatAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance flatDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance flatLocalTriangulated {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsTriangulated := B.triangulated
local instance flatLocalRetracts {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsStableUnderRetracts := B.retracts

variable {X : TestSpace} (B : LocalCategoryData X)
  (D : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B))
  [D.reflexive.IsTriangulated]
  (hTest : ∀ A : TestCategory X.top, D.reflexive ((coreToLocal B).obj A))

def flatToBoundedFunctor :
    LocalCategory (reflexiveLocalCategory B D hTest) ⥤ LocalCategory B where
  obj A := ⟨A.obj, by
    obtain ⟨Y, hY, ⟨e⟩⟩ := A.property
    exact B.objects.prop_of_iso e Y.property⟩
  map f := ObjectProperty.homMk f.hom

local instance flatToBoundedAdditive : (flatToBoundedFunctor B D hTest).Additive where
  map_add := by intros; rfl

theorem flatToBounded_reflexive (A : LocalCategory (reflexiveLocalCategory B D hTest)) :
    D.reflexive ((flatToBoundedFunctor B D hTest).obj A) := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := A.property
  exact D.reflexive.prop_of_iso (ObjectProperty.isoMk B.objects e) hY

def flatToBoundedUnderlying : flatToBoundedFunctor B D hTest ⋙ localInclusion B ≅
    localInclusion (reflexiveLocalCategory B D hTest) := Iso.refl _

@[instance_reducible] def flatToBoundedCommShift :
    (flatToBoundedFunctor B D hTest).CommShift ℤ :=
  Functor.CommShift.ofComp (flatToBoundedUnderlying B D hTest) ℤ

def flatDualFunctor :
    (LocalCategory (reflexiveLocalCategory B D hTest))ᵒᵖ ⥤
      LocalCategory (reflexiveLocalCategory B D hTest) :=
  (reflexiveLocalCategory B D hTest).objects.lift
    ((flatToBoundedFunctor B D hTest).op ⋙ D.functor ⋙ localInclusion B)
    (fun A => ⟨D.obj ((flatToBoundedFunctor B D hTest).obj A.unop),
      D.reflexive_dual _ (flatToBounded_reflexive B D hTest A.unop), ⟨Iso.refl _⟩⟩)

def flatBidual :
    𝟭 (LocalCategory (reflexiveLocalCategory B D hTest)) ≅
      (flatDualFunctor B D hTest).rightOp ⋙ flatDualFunctor B D hTest :=
  NatIso.ofComponents (fun A => by
    let A' := (flatToBoundedFunctor B D hTest).obj A
    haveI : IsIso (D.evaluation.app A') := flatToBounded_reflexive B D hTest A
    exact ObjectProperty.isoMk _ ((localInclusion B).mapIso (asIso (D.evaluation.app A')))) (by
      intro A C f
      apply (localInclusion (reflexiveLocalCategory B D hTest)).map_injective
      exact congrArg (localInclusion B).map
        (D.evaluation.naturality ((flatToBoundedFunctor B D hTest).map f)))

variable [D.functor.Additive] [D.functor.CommShift ℤ]

local instance flatDualAdditive : (flatDualFunctor B D hTest).Additive := by
  dsimp [flatDualFunctor]
  infer_instance

@[instance_reducible] def flatDualCommShift :
    (flatDualFunctor B D hTest).CommShift ℤ := by
  letI := flatToBoundedCommShift B D hTest
  exact ObjectProperty.commShiftLift (reflexiveLocalCategory B D hTest).objects
    ((flatToBoundedFunctor B D hTest).op ⋙ D.functor ⋙ localInclusion B) _

def flatDuality : Duality (LocalCategory (reflexiveLocalCategory B D hTest)) where
  functor := flatDualFunctor B D hTest
  bidual := flatBidual B D hTest
  coherence A := by
    apply (localInclusion (reflexiveLocalCategory B D hTest)).map_injective
    exact congrArg (localInclusion B).map
      (D.coherence ((flatToBoundedFunctor B D hTest).obj A))
  additive := inferInstance
  commShift := flatDualCommShift B D hTest



def flatToReflexiveFunctor : LocalCategory (reflexiveLocalCategory B D hTest) ⥤
    D.reflexive.FullSubcategory :=
  D.reflexive.lift (flatToBoundedFunctor B D hTest) (flatToBounded_reflexive B D hTest)

def flatToReflexiveUnderlying :
    flatToReflexiveFunctor B D hTest ⋙ D.reflexive.ι ≅ flatToBoundedFunctor B D hTest :=
  Iso.refl _

@[instance_reducible] def flatToReflexiveCommShift :
    (flatToReflexiveFunctor B D hTest).CommShift ℤ := by
  letI := flatToBoundedCommShift B D hTest
  exact ObjectProperty.commShiftLift D.reflexive (flatToBoundedFunctor B D hTest) _

def flatToReflexiveComparison :
    (flatDuality B D hTest).functor ⋙ flatToReflexiveFunctor B D hTest ≅
      (flatToReflexiveFunctor B D hTest).op ⋙ (reflexiveDuality D).functor := Iso.refl _

def flatToReflexiveNative : DualityFunctor (flatDuality B D hTest) (reflexiveDuality D) where
  functor := flatToReflexiveFunctor B D hTest
  comparison := flatToReflexiveComparison B D hTest
  coherent A := by
    apply D.reflexive.ι.map_injective
    change D.evaluation.app ((flatToBoundedFunctor B D hTest).obj A) ≫ 𝟙 _ =
      D.evaluation.app ((flatToBoundedFunctor B D hTest).obj A) ≫ D.map (𝟙 _)
    simp [Submission.Lib.HS304CategoricalForms.Biduality.map]


def flatToReflexiveFullyFaithful : (flatToReflexiveFunctor B D hTest).FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem flatToBounded_triangulated :
    letI := flatToBoundedCommShift B D hTest
    (flatToBoundedFunctor B D hTest).IsTriangulated := by
  letI := flatToBoundedCommShift B D hTest
  letI : NatTrans.CommShift (flatToBoundedUnderlying B D hTest).hom ℤ :=
    Functor.CommShift.ofComp_compatibility (flatToBoundedUnderlying B D hTest) ℤ
  apply (Functor.isTriangulated_iff_comp_right (flatToBoundedUnderlying B D hTest)).mpr
  infer_instance

def flatDualToBoundedComparison :
    flatDualFunctor B D hTest ⋙ flatToBoundedFunctor B D hTest ≅
      (flatToBoundedFunctor B D hTest).op ⋙ D.functor := Iso.refl _

theorem flatDualToBoundedComparison_commShift :
    letI := flatToBoundedCommShift B D hTest
    letI := flatDualCommShift B D hTest
    NatTrans.CommShift (flatDualToBoundedComparison B D hTest).hom ℤ := by
  letI := flatToBoundedCommShift B D hTest
  letI := flatDualCommShift B D hTest
  let G := flatToBoundedFunctor B D hTest
  let K := flatDualFunctor B D hTest
  let y := flatToBoundedUnderlying B D hTest
  let z : K ⋙ localInclusion (reflexiveLocalCategory B D hTest) ≅
      G.op ⋙ D.functor ⋙ localInclusion B :=
    (reflexiveLocalCategory B D hTest).objects.liftCompιIso _ _
  letI : NatTrans.CommShift y.hom ℤ := Functor.CommShift.ofComp_compatibility y ℤ
  letI : NatTrans.CommShift z.hom ℤ :=
    ObjectProperty.commShift_liftCompιIso_hom _ _ _
  let c := Functor.associator K G (localInclusion B) ≪≫
    isoWhiskerLeft K y ≪≫ z ≪≫ (Functor.associator G.op D.functor (localInclusion B)).symm
  have hc : NatTrans.CommShift c.hom ℤ := by dsimp [c]; infer_instance
  refine NatTrans.CommShift.of_comp_faithful (G := localInclusion B) (h := ?_)
  have heq : Functor.whiskerRight (flatDualToBoundedComparison B D hTest).hom
      (localInclusion B) = c.hom := by
    ext Y
    dsimp [c, y, z, G, K, flatToBoundedUnderlying, flatDualToBoundedComparison,
      ObjectProperty.liftCompιIso]
    simp <;> rfl
  rw [heq]
  exact hc


theorem flatDuality_linear
    (hD : ∀ (A C : LocalCategory B) (r : ℝ) (f : A ⟶ C),
      D.map (r • f) = r • D.map f)
    (A C : LocalCategory (reflexiveLocalCategory B D hTest)) (r : ℝ) (f : A ⟶ C) :
    (flatDuality B D hTest).map (r • f) = r • (flatDuality B D hTest).map f := by
  apply ObjectProperty.hom_ext
  exact congrArg (fun f => f.hom)
    (hD _ _ r ((flatToBoundedFunctor B D hTest).map f))

def flatToReflexiveExact : ExactDualityFunctor (flatDuality B D hTest) (reflexiveDuality D) where
  toDualityFunctor := flatToReflexiveNative B D hTest
  additive := by
    dsimp [flatToReflexiveFunctor, flatToReflexiveNative]
    infer_instance
  commShift := flatToReflexiveCommShift B D hTest
  distinguished := by
    letI := flatToBoundedCommShift B D hTest
    letI := flatToReflexiveCommShift B D hTest
    letI : (flatToBoundedFunctor B D hTest).IsTriangulated := flatToBounded_triangulated B D hTest
    haveI : (flatToReflexiveFunctor B D hTest).IsTriangulated := by
      dsimp [flatToReflexiveFunctor]
      infer_instance
    exact (flatToReflexiveFunctor B D hTest).map_distinguished
  comparisonShift := by
    let G := flatToBoundedFunctor B D hTest
    let R := flatToReflexiveNative B D hTest
    let K := flatDuality B D hTest
    let N := reflexiveDuality D
    letI : G.CommShift ℤ := flatToBoundedCommShift B D hTest
    letI : R.functor.CommShift ℤ := flatToReflexiveCommShift B D hTest
    letI : K.functor.CommShift ℤ := K.commShift
    letI : N.functor.CommShift ℤ := N.commShift
    let a : R.functor ⋙ D.reflexive.ι ≅ G := flatToReflexiveUnderlying B D hTest
    let d : K.functor ⋙ G ≅ G.op ⋙ D.functor := flatDualToBoundedComparison B D hTest
    let b : N.functor ⋙ D.reflexive.ι ≅ D.reflexive.ι.op ⋙ D.functor :=
      D.reflexive.liftCompιIso (D.reflexive.ι.op ⋙ D.functor) _
    letI : NatTrans.CommShift a.hom ℤ := ObjectProperty.commShift_liftCompιIso_hom _ _ _
    letI : NatTrans.CommShift d.hom ℤ := flatDualToBoundedComparison_commShift B D hTest
    letI : NatTrans.CommShift b.hom ℤ := ObjectProperty.commShift_liftCompιIso_hom _ _ _
    letI := Submission.Obl.hs304_open_core_image_duality.oppositeCompositionShift
      R.functor D.reflexive.ι
    let c₁ := Functor.associator K.functor R.functor D.reflexive.ι ≪≫
      isoWhiskerLeft K.functor a ≪≫ d
    letI : NatTrans.CommShift c₁.hom ℤ := by dsimp [c₁]; infer_instance
    let c₂ := isoWhiskerRight (NatIso.op a) D.functor ≪≫
      isoWhiskerRight (Functor.opComp R.functor D.reflexive.ι) D.functor
    letI : NatTrans.CommShift c₂.hom ℤ := by dsimp [c₂]; infer_instance
    let c₃ := Functor.associator R.functor.op D.reflexive.ι.op D.functor ≪≫
      isoWhiskerLeft R.functor.op b.symm ≪≫ (Functor.associator _ _ _).symm
    letI : NatTrans.CommShift c₃.hom ℤ := by dsimp [c₃]; infer_instance
    let c := c₁ ≪≫ c₂ ≪≫ c₃
    have hc : NatTrans.CommShift c.hom ℤ := by dsimp [c]; infer_instance
    refine NatTrans.CommShift.of_comp_faithful (G := D.reflexive.ι) (h := ?_)
    have heq : Functor.whiskerRight R.comparison.hom D.reflexive.ι = c.hom := by
      ext Y
      dsimp [c, c₁, c₂, c₃, a, b, d, R, G, K, N, flatToReflexiveNative,
        flatToReflexiveComparison, flatToReflexiveUnderlying, flatDualToBoundedComparison,
        ObjectProperty.liftCompιIso]
      erw [D.functor.map_id]
      simp <;> rfl
    rw [heq]
    exact hc


def flatFormOfReflexive (A : (reflexiveDuality D).Form) : (flatDuality B D hTest).Form where
  obj := (reflexiveLocalFunctor B D hTest).obj A.obj
  pairing := ObjectProperty.isoMk _ ((D.reflexive.ι ⋙ localInclusion B).mapIso A.pairing)
  symmetric := by
    apply (localInclusion (reflexiveLocalCategory B D hTest)).map_injective
    exact congrArg (D.reflexive.ι ⋙ localInclusion B).map A.symmetric


/-- Full native exactness passes through the actual fully faithful realization. -/
theorem flatDuality_isExact (hD : (reflexiveDuality D).IsExact) :
    (flatDuality B D hTest).IsExact := by
  letI : (flatToReflexiveExact B D hTest).functor.Full :=
    (flatToReflexiveFullyFaithful B D hTest).full
  letI : (flatToReflexiveExact B D hTest).functor.Faithful :=
    (flatToReflexiveFullyFaithful B D hTest).faithful
  exact Submission.Lib.HS304SemialgebraicWitt.native_exact_of_full_faithful
    (flatToReflexiveExact B D hTest) hD


/-- The specified shift-compatible raw evaluation supplies full native exactness
on the actual ambient local category. -/
theorem flatDuality_isExact_of_commShift [D.functor.IsTriangulated]
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) : (flatDuality B D hTest).IsExact :=
  flatDuality_isExact B D hTest (reflexiveDuality_isExact D hD)

end
end Submission.Obl.hs304_local_verdier_theory_exists
