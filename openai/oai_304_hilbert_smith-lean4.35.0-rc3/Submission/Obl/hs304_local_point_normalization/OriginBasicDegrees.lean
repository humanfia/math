import Submission.Obl.hs304_local_point_normalization.PointAlgebra
import Submission.Obl.hs304_local_point_normalization.CostalkZero
import Submission.Obl.hs304_verdier_sphere_line.DerivedHeart

/-! The zero-dimensional and nonpositive-degree parts of the actual Euclidean
origin costalk calculation. Positive-dimensional positive-degree cohomology is
left to the supported-section calculation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical

noncomputable section

local instance basicOriginDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance basicOriginSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance basicOriginAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance basicOriginPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance basicOriginPointCompact : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  exact isCompact_iff_compactSpace.mp isCompact_singleton
local instance basicOriginPointT2 : T2Space TestSpace.point.top := by
  change T2Space ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance basicOriginEuclidT2 (n : ℕ) : T2Space (euclid n).top := by
  change T2Space ↥(⊤ : Opens (EuclideanSpace ℝ (Fin n)))
  infer_instance
local instance basicOriginZeroSubsingleton : Subsingleton (euclid 0).top := by
  change Subsingleton ↥(⊤ : Opens (EuclideanSpace ℝ (Fin 0)))
  infer_instance

/-- The actual derived image at the origin is the ordinary skyscraper single. -/
def originSkyscraperSingleIso (n : ℕ) :
    originSkyscraper n ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf (euclid n).top) 0).obj
      ((skyscraperSheafFunctor (⟨0, trivial⟩ : (euclid n).top)).obj (ModuleCat.of ℝ ℝ)) :=
  Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonDerivedConstantPushIso
    TestSpace.point.top (euclid n).top ⟨0, rfl⟩ ⟨0, trivial⟩ 0

/-- Negative origin costalk degrees vanish in every dimension. -/
theorem originCostalk_negative (n : ℕ) (k : ℤ) (hk : k < 0) :
    Subsingleton (originSkyscraper n ⟶ (realConstantComplex (euclid n).top)⟦k⟧) := by
  let t := DerivedCategory.Plus.TStructure.t (C := RealSheaf (euclid n).top)
  haveI : (realConstantComplex (euclid n).top).IsGE 0 := by
    dsimp [realConstantComplex]
    infer_instance
  haveI : t.IsGE ((realConstantComplex (euclid n).top)⟦k⟧) (-k) :=
    t.isGE_shift (realConstantComplex (euclid n).top) 0 k (-k) (by omega)
  have hz (a : originSkyscraper n ⟶ (realConstantComplex (euclid n).top)⟦k⟧) : a = 0 := by
    apply (cancel_epi (originSkyscraperSingleIso n).inv).mp
    simpa using t.zero ((originSkyscraperSingleIso n).inv ≫ a) 0 (-k) (by omega)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- The origin is not isolated in positive-dimensional Euclidean space. -/
theorem euclid_origin_not_isOpen (n : ℕ) (hn : 0 < n) :
    ¬ IsOpen ({(⟨0, trivial⟩ : (euclid n).top)} : Set (euclid n).top) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  intro h
  have he : IsOpen ((Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))) ''
      {(⟨0, trivial⟩ : (euclid n).top)}) :=
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))).isOpenMap _ h
  exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin n)) (by simpa using he)

/-- Degree zero also vanishes at a positive-dimensional Euclidean origin. -/
theorem originCostalk_zero (n : ℕ) (hn : 0 < n) :
    Subsingleton (originSkyscraper n ⟶ (realConstantComplex (euclid n).top)⟦(0 : ℤ)⟧) := by
  let X := (euclid n).top
  let P := (skyscraperSheafFunctor (X := X) (⟨0, trivial⟩ : X)).obj (ModuleCat.of ℝ ℝ)
  haveI : Subsingleton (P ⟶ realConstant X) := ⟨fun f g =>
    (skyscraperHomConstant_eq_zero _ (euclid_origin_not_isOpen n hn) _ f).trans
      (skyscraperHomConstant_eq_zero _ (euclid_origin_not_isOpen n hn) _ g).symm⟩
  let e := (Iso.homCongr (originSkyscraperSingleIso n)
    ((shiftFunctorZero (Ambient X) ℤ).app (realConstantComplex X))).trans
      (Submission.Obl.hs304_verdier_sphere_line.singleFullyFaithful X).homEquiv.symm
  exact e.subsingleton

/-- In dimension zero the origin skyscraper is the actual constant complex. -/
def originZeroConstantIso : originSkyscraper 0 ≅ realConstantComplex (euclid 0).top :=
  originSkyscraperSingleIso 0 ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (euclid 0).top) 0).mapIso
      ((singletonSheafSectionsIso (euclid 0).top ⟨0, trivial⟩
        (realConstant (euclid 0).top) ≪≫
        (skyscraperSheafFunctor (X := (euclid 0).top) (⟨0, trivial⟩ : (euclid 0).top)).mapIso
          (singletonConstantSectionsIso (euclid 0).top ⟨0, trivial⟩)).symm)

/-- All nonzero costalk degrees vanish in dimension zero. -/
theorem originZeroCostalk_vanish (k : ℤ) (hk : k ≠ 0) :
    Subsingleton (originSkyscraper 0 ⟶ (realConstantComplex (euclid 0).top)⟦k⟧) := by
  let X := (euclid 0).top
  letI : Projective (realConstant X) := singletonConstant_projective X ⟨0, trivial⟩
  let e := (Linear.homCongr ℝ originZeroConstantIso (Iso.refl _)).trans
    (plusProjectiveHomologyLinearEquiv ℝ (realConstant X) ((realConstantComplex X)⟦k⟧) 0)
  have h : IsZero (cohomologySheaf X ((realConstantComplex X)⟦k⟧) 0) := by
    simpa only [neg_neg] using
      Submission.Obl.hs304_local_dual_stalk_costalk_zero.constantShiftCohomologyIsZero X (-k) 0
        (by omega)
  haveI : Subsingleton (realConstant X ⟶
      (DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0).obj
        ((realConstantComplex X)⟦k⟧)) := ⟨h.eq_of_tgt⟩
  exact e.toEquiv.subsingleton

/-- The zero-dimensional top origin costalk is a real line, with the actual scalars. -/
def originZeroCostalkLineEquiv :
    (originSkyscraper 0 ⟶ (realConstantComplex (euclid 0).top)⟦(0 : ℤ)⟧) ≃ₗ[ℝ] ℝ := by
  let X := (euclid 0).top
  letI : Projective (realConstant X) := singletonConstant_projective X ⟨0, trivial⟩
  exact (Linear.homCongr ℝ originZeroConstantIso
    ((shiftFunctorZero (Ambient X) ℤ).app (realConstantComplex X))).trans
      ((plusProjectiveHomologyLinearEquiv ℝ (realConstant X) (realConstantComplex X) 0).trans
        ((Linear.homCongr ℝ (Iso.refl _)
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) 0).app
            (realConstant X))).trans
          ((constantHomSectionsLinearEquiv X (realConstant X)).trans
            (singletonConstantSectionsIso X ⟨0, trivial⟩).toLinearEquiv)))

/-- The full Euclidean-origin calculation in dimension zero. -/
theorem originLocalCohomology_zero : OriginLocalCohomology 0 where
  vanish k hk := originZeroCostalk_vanish k (by simpa using hk)
  line := by simpa using originZeroCostalkLineEquiv.finrank_eq

end
end Submission.Obl.hs304_local_point_normalization
