import Submission.Obl.hs304_compact_character_class_covariance.LocalCocycles
import Submission.Obl.hs304_compact_character_class_covariance.ComplexCycles
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Lib.HS304TestTopology.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_verdier_sphere_line

noncomputable section

local instance cycleRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).Additive where
  map_add := by intros; rfl

local instance cycleRestrictionZero {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesZeroMorphisms :=
  coefficientRestriction_preservesZeroMorphisms ℝ U

local instance cycleRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- Sections of the actual restricted sheaf over its whole space are the
sections of the original sheaf over the chosen open set. -/
def openRestrictionSectionsIso (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X) :
    ((coefficientRestriction ℝ U).obj F).obj.obj (op ⊤) ≅ F.obj.obj (op U) := by
  have ht : (openInclusion_isOpenEmbedding U).functor.obj ⊤ = U := by
    ext x
    change (∃ u : U, u ∈ (⊤ : Opens U) ∧ (u.val : X) = x) ↔ x ∈ U
    simp only [Opens.mem_top, true_and]
    exact ⟨fun ⟨u, h⟩ => h ▸ u.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact F.obj.mapIso (eqToIso (congrArg op ht))

theorem openRestrictionSectionsIso_naturality (X : TopCat.{0}) (U : Opens X)
    {F G : RealSheaf X} (f : F ⟶ G) :
    ((coefficientRestriction ℝ U).map f).hom.app (op ⊤) ≫
        (openRestrictionSectionsIso X U G).hom =
      (openRestrictionSectionsIso X U F).hom ≫ f.hom.app (op U) := by
  exact (f.hom.naturality _).symm

/-- The accepted section constructor gives a map from the local constant
line into the restricted cycles sheaf. -/
def localCyclesHom (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex (RealSheaf X) ℤ) (q : ℤ)
    (s : (K.cycles q).obj.obj (op U)) :
    lcSheaf (TopCat.of U) ⟶ (coefficientRestriction ℝ U).obj (K.cycles q) :=
  homOfSection _ ((openRestrictionSectionsIso X U (K.cycles q)).inv s)

theorem localCyclesHom_unit (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex (RealSheaf X) ℤ) (q : ℤ)
    (s : (K.cycles q).obj.obj (op U)) :
    (openRestrictionSectionsIso X U (K.cycles q)).hom
      (evalOne (localCyclesHom X U K q s)) = s := by
  rw [localCyclesHom, evalOne_homOfSection]
  exact congrArg (fun f => f s) (openRestrictionSectionsIso X U (K.cycles q)).inv_hom_id

/-- A local cycle defines an actual cochain map from a constant single.
No injectivity or acyclicity premise is needed for this construction. -/
def localCycleMap (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex (RealSheaf X) ℤ) (q : ℤ)
    (s : (K.cycles q).obj.obj (op U)) :
    (CochainComplex.singleFunctor (RealSheaf (TopCat.of U)) q).obj (lcSheaf (TopCat.of U)) ⟶
      ((coefficientRestriction ℝ U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K := by
  let R := coefficientRestriction ℝ U
  refine HomologicalComplex.mkHomFromSingle
    (localCyclesHom X U K q s ≫ R.map (K.iCycles q)) ?_
  intro k hk
  change (localCyclesHom X U K q s ≫ R.map (K.iCycles q)) ≫ R.map (K.d q k) = 0
  rw [Category.assoc, ← R.map_comp, K.iCycles_d, R.map_zero, comp_zero]

/-- The chosen homology comparison for the actual degreewise restriction. -/
def localRestrictionHomologyIso (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex (RealSheaf X) ℤ) (q : ℤ) :
    (((coefficientRestriction ℝ U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology q ≅
      (coefficientRestriction ℝ U).obj (K.homology q) := by
  let R := coefficientRestriction ℝ U
  letI : R.PreservesZeroMorphisms := cycleRestrictionZero U
  letI : R.PreservesHomology := cycleRestrictionExact U
  exact (K.sc q).mapHomologyIso R

/-- The cohomology class of the constructed map is the prescribed local
cycle, using the actual exact-restriction homology comparison. -/
theorem localCycleMap_homology (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex (RealSheaf X) ℤ) (q : ℤ)
    (s : (K.cycles q).obj.obj (op U)) :
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) q
      (lcSheaf (TopCat.of U))).inv ≫
        HomologicalComplex.homologyMap (localCycleMap X U K q s) q ≫
          (localRestrictionHomologyIso X U K q).hom =
      localCyclesHom X U K q s ≫ (coefficientRestriction ℝ U).map (K.homologyπ q) := by
  apply homologyMap_of_cycle_component (coefficientRestriction ℝ U) K q
    (lcSheaf (TopCat.of U)) (localCyclesHom X U K q s) (localCycleMap X U K q s)
  simp [localCycleMap, HomologicalComplex.mkHomFromSingle_f]

/-- Evaluating that cohomology map on the constant unit gives the original
local homology class. -/
theorem localCycleMap_unit_class (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex (RealSheaf X) ℤ) (q : ℤ)
    (s : (K.cycles q).obj.obj (op U)) :
    (openRestrictionSectionsIso X U (K.homology q)).hom
      (evalOne ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) q
        (lcSheaf (TopCat.of U))).inv ≫
          HomologicalComplex.homologyMap (localCycleMap X U K q s) q ≫
            (localRestrictionHomologyIso X U K q).hom)) =
      (K.homologyπ q).hom.app (op U) s := by
  rw [localCycleMap_homology, evalOne_comp]
  have h := congrArg (fun f => f (evalOne (localCyclesHom X U K q s)))
    (openRestrictionSectionsIso_naturality X U (K.homologyπ q))
  change (openRestrictionSectionsIso X U (K.homology q)).hom
      (((coefficientRestriction ℝ U).map (K.homologyπ q)).hom.app (op ⊤)
        (evalOne (localCyclesHom X U K q s))) =
    (K.homologyπ q).hom.app (op U)
      ((openRestrictionSectionsIso X U (K.cycles q)).hom
        (evalOne (localCyclesHom X U K q s))) at h
  rw [localCyclesHom_unit] at h
  exact h

end
end Submission.Obl.hs304_compact_character_class_covariance
