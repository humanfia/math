-- Adapted from: here:o164
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.TestPush
import Submission.Lib.HS304CompactSourceFunctors.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304CompactSourceFunctors

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt

noncomputable section

section General

variable (R : Type*) [Ring R]

local instance liftLinear {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    (P : ObjectProperty D) (F : C ⥤ D) (hF : ∀ A, P (F.obj A)) [F.Linear R] :
    (P.lift F hF).Linear R where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    exact F.map_smul r f

/-- Scalars can be checked on the objects of any essentially surjective linear functor. -/
theorem linear_of_essSurj_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    [Linear R A] [Linear R B] [Linear R C]
    (F : A ⥤ B) (G : B ⥤ C) [F.Linear R] [F.EssSurj] [(F ⋙ G).Linear R] :
    G.Linear R := by
  apply (Functor.linear_iff R G).2
  intro b r
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) b
  have h := (F ⋙ G).map_smul r (𝟙 a)
  change G.map (F.map (r • 𝟙 a)) = r • G.map (F.map (𝟙 a)) at h
  rw [F.map_smul, F.map_id, G.map_id] at h
  calc
    G.map (r • 𝟙 b) = G.map (e.inv ≫ (r • 𝟙 (F.obj a)) ≫ e.hom) := by
      congr 1
      simp
    _ = r • 𝟙 (G.obj b) := by
      rw [G.map_comp, G.map_comp, h]
      simp [← G.map_comp]

local instance mapHomotopyPlusLinear {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] :
    F.mapHomotopyCategoryPlus.Linear R := by
  dsimp only [Functor.mapHomotopyCategoryPlus]
  infer_instance

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [Linear R C] [Linear R D]

local instance derivedQhPlusLinear [HasDerivedCategory C] :
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus C ⥤ DerivedCategory.Plus C).Linear R := by
  dsimp only [DerivedCategory.Plus.Qh]
  infer_instance

/-- The actual bounded-below right derived functor preserves the coefficient scalars. -/
theorem rightDerivedFunctorPlus_linear [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [F.Linear R] :
    F.rightDerivedFunctorPlus.Linear R := by
  haveI : (InjectiveObject.ι C).Linear R := by
    constructor
    intro A B f r
    rfl
  let I := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  haveI : I.Linear R := by
    dsimp [I]
    infer_instance
  let η := whiskerLeft I F.rightDerivedFunctorPlusUnith
  have hη : IsIso η := by
    have h (K : HomotopyCategory.Plus (InjectiveObject C)) : IsIso (η.app K) := by
      dsimp [η, I]
      infer_instance
    exact NatIso.isIso_of_isIso_app η
  letI := hη
  haveI : ((I ⋙ DerivedCategory.Plus.Qh) ⋙ F.rightDerivedFunctorPlus).Linear R :=
    Functor.linear_of_iso R
      (asIso η ≪≫ (Functor.associator I DerivedCategory.Plus.Qh
        F.rightDerivedFunctorPlus).symm)
  exact linear_of_essSurj_comp R (I ⋙ DerivedCategory.Plus.Qh) F.rightDerivedFunctorPlus

end General

local instance derivedLinearChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance derivedLinearSheaf (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance derivedLinearAmbient (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance derivedLinearTests (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X
local instance derivedLinearTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

local instance ordinaryPushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Linear ℝ where
  map_smul f r := rfl

local instance ordinaryPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

theorem derivedPush_linear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Linear ℝ :=
  rightDerivedFunctorPlus_linear ℝ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f)

theorem testPush_linear {X Y : TopCat.{0}} (f : X ⟶ Y) : (testPush f).Linear ℝ := by
  haveI := derivedPush_linear f
  constructor
  intro A B a r
  apply ObjectProperty.hom_ext
  exact (derivedPush f).map_smul r a.hom

theorem ambientOpenRestriction_linear (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (ambientOpenRestriction X U i hi).functor.Linear ℝ := by
  haveI : (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
  haveI : (openSheafRestriction i hi).Linear ℝ := ⟨by intros; rfl⟩
  exact rightDerivedFunctorPlus_linear ℝ (openSheafRestriction i hi)

end

end Submission.Lib.HS304CompactSourceFunctors
