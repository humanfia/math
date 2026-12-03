import Submission.Lib.HS304SheetGeometry.Source
import Submission.Obl.hs304_sheet_projector_conjugacy.LocalCoefficientIsometry
import Submission.Obl.hs304_sheet_projector_conjugacy.PlaneCoefficientCircle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304SheetGeometry
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance sourcePhaseDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sourcePhaseTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance sourcePhaseTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sourcePhaseRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
local instance sourcePhaseRestrictionExact {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).PreservesHomology := openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The canonical sheafification comparison intertwines a constant complex phase. -/
theorem constantLocallyConstant_circle (X : TopCat.{0}) (z : Circle) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)).map
        ((z : ℂ) • 𝟙 (ModuleCat.of ℂ ℂ)) ≫
      (constantSheafLocallyConstantIso ℂ X).hom =
    (constantSheafLocallyConstantIso ℂ X).hom ≫
      (complexMultiplier X (LocallyConstant.const X z)).hom := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology X) _ _
    (Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf ℂ X).property
  change toSheafify _ _ ≫ (sheafifyMap _ _ ≫ sheafifyLift _ _ _) =
    toSheafify _ _ ≫ (sheafifyLift _ _ _ ≫ _)
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    toSheafify_sheafifyLift, ← Category.assoc, toSheafify_sheafifyLift]
  ext O s x
  rfl

/-- Restricting coefficients keeps the same constant scalar square. -/
theorem restrictedConstantLocallyConstant_circle (X : TopCat.{0}) (z : Circle) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
        (complexPlaneScalarMap (z : ℂ)) ≫
      (restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)).hom =
    (restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)).hom ≫
      (moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).map
        (complexMultiplier X (LocallyConstant.const X z)).hom := by
  let K := moduleSheafRestrictScalars (algebraMap ℝ ℂ) X
  let η := constantCommuteCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars (algebraMap ℝ ℂ))
  have hη := η.inv.naturality ((z : ℂ) • 𝟙 (ModuleCat.of ℂ ℂ))
  change (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
      (complexPlaneScalarMap (z : ℂ)) ≫ η.inv.app (ModuleCat.of ℂ ℂ) =
    η.inv.app (ModuleCat.of ℂ ℂ) ≫ K.map
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)).map
        ((z : ℂ) • 𝟙 (ModuleCat.of ℂ ℂ))) at hη
  have hL := congrArg K.map (constantLocallyConstant_circle X z)
  simp only [Functor.map_comp] at hL
  change _ ≫ (η.inv.app (ModuleCat.of ℂ ℂ) ≫ _) =
    (η.inv.app (ModuleCat.of ℂ ℂ) ≫ _) ≫ _
  rw [← Category.assoc, hη]
  simp only [Category.assoc]
  exact congrArg (fun q => η.inv.app (ModuleCat.of ℂ ℂ) ≫ q) hL

/-- The full inclusion retains the exact source coefficient multiplier. -/
theorem sourceCircleIso_coefficient {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (u : LocallyConstant U Circle) :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
        (sourceCircleIso T U u).hom ≫ (sourceCoefficientIso T U).hom =
    (sourceCoefficientIso T U).hom ≫
      (DerivedCategory.Plus.singleFunctor
        (RealSheaf (openSpace (TestSpace.sphere (2 * j + 3)) U).top) 0).map
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ)
          (openSpace (TestSpace.sphere (2 * j + 3)) U).top).map (complexMultiplier _ u).hom) := by
  simp only [sourceCircleIso, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual real coefficient map is constant on every phase-constant open. -/
theorem realMultiplier_eq_on_open (X : TopCat.{0}) (u : LocallyConstant X Circle)
    (z : Circle) (V : Opens X) (hu : ∀ x ∈ V, u x = z) :
    (coefficientRestriction ℝ V).map
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).map (complexMultiplier X u).hom) =
    (coefficientRestriction ℝ V).map
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).map
          (complexMultiplier X (LocallyConstant.const X z)).hom) := by
  apply (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of V)).map_injective
  ext O s
  change LocallyConstant ((openInclusion_isOpenEmbedding V).functor.obj O) ℂ at s
  apply LocallyConstant.ext
  intro x
  change (u x.1 : ℂ) * s x = (z : ℂ) * s x
  rw [hu x.1 (by
    obtain ⟨y, hy, he⟩ := x.2
    change (y : X) = x.1 at he
    exact he ▸ y.2)]

/-- Restrict the actual constant sphere-plane circle isometry. -/
def sourceConstantCircleIsometry {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) (z : Circle) :
    (sourceForm T U).Isometry (sourceForm T U) :=
  Submission.Lib.HS304SemialgebraicWitt.nativeMapIsometry
    (T.localTheory.restrict (TestSpace.sphere (2 * j + 3))
      (openSpace (TestSpace.sphere (2 * j + 3)) U) (sourceInclusion U)
      (sourceInclusion_open U)).toDualityFunctor
    (Submission.Lib.HS304SemialgebraicWitt.nativeMapIsometry
      (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).toDualityFunctor
      (spherePlaneCircleIsometry T z))

/-- The specified constant native isometry is exactly the constant phase
through the fixed source coefficient comparison. -/
theorem sourceConstantCircleIsometry_coefficient {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (z : Circle) :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
        (sourceConstantCircleIsometry T U z).iso.hom ≫ (sourceCoefficientIso T U).hom =
    (sourceCoefficientIso T U).hom ≫
      (DerivedCategory.Plus.singleFunctor
        (RealSheaf (openSpace (TestSpace.sphere (2 * j + 3)) U).top) 0).map
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ)
          (openSpace (TestSpace.sphere (2 * j + 3)) U).top).map
          (complexMultiplier _ (LocallyConstant.const _ z)).hom) := by
  let S := TestSpace.sphere (2 * j + 3)
  let Z := openSpace S U
  let i := sourceInclusion U
  let hi := sourceInclusion_open U
  let I := (T.inclusionDuality S).functor
  let J := localInclusion (T.localData Z)
  let K := localInclusion (T.localData S)
  let R := T.localTheory.restrict S Z i hi
  let G := T.localTheory.ambientRestriction S Z i hi
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf Z.top) 0
  let C := constantSheaf (Opens.grothendieckTopology S.top) (ModuleCat.{0} ℝ)
  let H := openSheafRestriction i hi
  let a := (spherePlane T).obj
  let v := (spherePlaneCircleIsometry T z).iso.hom
  let m := complexPlaneScalarMap (z : ℂ)
  let w := (sourceConstantCircleIsometry T U z).iso.hom
  have hw : w = R.functor.map (I.map v) := rfl
  have h₀ := (T.localTheory.restrictionUnderlying S Z i hi).hom.naturality (I.map v)
  change J.map (R.functor.map (I.map v)) ≫ _ =
    _ ≫ G.functor.map (K.map (I.map v)) at h₀
  have h₁ := congrArg K.map ((T.inclusionUnderlying S).hom.naturality v)
  simp only [Functor.map_comp] at h₁
  have h₂ := spherePlaneCoefficientMap_circle T z
  have h₁' := congrArg G.functor.map h₁
  have h₂' := congrArg G.functor.map h₂
  simp only [Functor.map_comp] at h₁' h₂'
  have h₃ := (restrictionDerivedIso i hi G).hom.naturality
    ((constantComplexFunctor S.top).map m)
  have h₄ := exactDerivedSingleIso_naturality H 0 (C.map m)
  have h₅ := congrArg F.map ((openConstantIso ℝ (TopCat.ofHom i) hi).hom.naturality m)
  have h₆ := congrArg F.map (restrictedConstantLocallyConstant_circle Z.top z)
  simp only [Functor.map_comp] at h₅ h₆
  have chain {A B C' : Ambient Z.top} {a' : A ⟶ A} {b' : B ⟶ B}
      {c' : C' ⟶ C'} {v' : A ⟶ B} {w' : B ⟶ C'}
      (hv' : a' ≫ v' = v' ≫ b') (hw' : b' ≫ w' = w' ≫ c') :
      a' ≫ (v' ≫ w') = (v' ≫ w') ≫ c' := by
    rw [← Category.assoc, hv', Category.assoc, hw', Category.assoc]
  have h := chain h₀ (chain h₁' (chain h₂' (chain h₃ (chain h₄ (chain h₅ h₆)))))
  simpa only [sourceCoefficientIso, Iso.trans_hom, Functor.mapIso_hom,
    asIso_hom, Category.assoc, Iso.app_hom, Chart.coefficient, sourceForm,
    hw, w, S, Z, i, hi, I, J, K, R, G, F, H, C, v, m]
    using h

/-- The literal constant multiplier is the restriction of the global circle matrix. -/
theorem sourceCircleIso_const_hom {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (z : Circle) :
    (sourceCircleIso T U (LocallyConstant.const U z)).hom =
      (sourceConstantCircleIsometry T U z).iso.hom := by
  apply (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map_injective
  apply (cancel_mono (sourceCoefficientIso T U).hom).mp
  exact (sourceCircleIso_coefficient T U (LocallyConstant.const U z)).trans
    (sourceConstantCircleIsometry_coefficient T U z).symm

/-- Every constant phase preserves the exact source pairing. -/
theorem sourceCircleIso_const_preserves {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (z : Circle) :
    SourcePreserves T U (LocallyConstant.const U z) := by
  change _ ≫ _ ≫ _ = _
  rw [sourceCircleIso_const_hom]
  exact (sourceConstantCircleIsometry T U z).preserves

/-- The literal lift of every locally constant unit coefficient multiplier
preserves the actual restricted sphere-plane pairing. -/
theorem sourceCircleIso_preserves {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (u : LocallyConstant U Circle) :
    SourcePreserves T U u := by
  let X := openSpace (TestSpace.sphere (2 * j + 3)) U
  exact locallyConstantCoefficient_preserves T.localTheory (sourceForm T U)
    (sourceCoefficientIso T U)
    (fun v => (moduleSheafRestrictScalars (algebraMap ℝ ℂ) X.top).map
      (complexMultiplier X.top v).hom)
    (sourceCircleIso T U) (sourceCircleIso_coefficient T U)
    (realMultiplier_eq_on_open X.top) (sourceCircleIso_const_preserves T U) u

end
end Submission.Obl.hs304_sheet_projector_conjugacy
