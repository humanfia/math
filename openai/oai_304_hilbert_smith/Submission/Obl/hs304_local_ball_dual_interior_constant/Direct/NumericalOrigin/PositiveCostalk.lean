-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/PositiveCostalk.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/PositiveCostalk.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ResolutionData
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.DerivedHom
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.SupportCohomology
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.Homeomorphism
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.InjectiveExtLinear
import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Abelian
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded
open LocalCohomology
open scoped Classical

noncomputable section

local instance positiveChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance positiveSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance positiveAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance positiveHasExt (X : TopCat.{0}) : HasExt.{0} (RealSheaf X) :=
  hasExt_of_enoughInjectives _

/-- The positive-degree costalk is actual cohomology of the complex of
point-supported sections in an injective resolution. -/
def pointCostalkSupportLinearEquiv (X : TopCat.{0}) [T2Space X] (z : X)
    (R : InjectiveResolution (realConstant X)) (p : ℕ) :
    pointCostalkHom X z ((p + 1 : ℕ) : ℤ) ≃ₗ[ℝ]
      (pointSupportComplex R.cochainComplex z).homology (p + 1 : ℤ) := by
  let F := (linearCoyoneda ℝ (RealSheaf X)).obj
    (op ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)))
  exact (pointCostalkExtLinearEquiv X z (p + 1)).trans
    ((InjectiveHomology.extLinearEquivHomology (R := ℝ) R p).trans
      ((mappedResolutionPositiveHomologyIso F _ R p).toLinearEquiv.symm.trans
        (pointHomologyCoyonedaIso X z R.cochainComplex (p + 1 : ℤ)).toLinearEquiv))

/-- The support condition used by the coordinate induction agrees with
the literal point-support submodule. -/
lemma pointSupport_iff_vanishes {X : TopCat.{0}} [T1Space X]
    (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r : ℤ)
    (s : (I.X r).obj.obj (op ⊤)) :
    s ∈ pointSupportedSections z (I.X r) ↔
      VanishesOn I (⟨{z}ᶜ, isClosed_singleton.isOpen_compl⟩ : Opens X) s := by
  constructor
  · intro hs
    exact hs _ (by simp)
  · intro hs U hz
    apply hs.res_eq_zero le_top
    intro x hx
    change x ≠ z
    intro h
    exact hz (h ▸ hx)

/-- Raw cocycles used in the costalk bridge agree with the cocycles
used in the coordinate-support calculation. -/
def pointSupportCoordinateCyclesEquiv {X : TopCat.{0}} [T1Space X]
    (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r : ℤ) :
    pointSupportCocycles I z r ≃ₗ[ℝ]
      supportedCocycles I (⟨{z}ᶜ, isClosed_singleton.isOpen_compl⟩ : Opens X) ⊤ r where
  toFun s := ⟨s.val, (pointSupport_iff_vanishes I z r s.val).mp s.property.1, by
    intro q
    by_cases hq : r + 1 = q
    · subst hq
      exact s.property.2
    · exact d_shape hq s.val⟩
  invFun s := ⟨s.val, (pointSupport_iff_vanishes I z r s.val).mpr s.property.1,
    s.property.2 (r + 1)⟩
  left_inv s := by apply Subtype.ext; rfl
  right_inv s := by apply Subtype.ext; rfl
  map_add' s t := by apply Subtype.ext; rfl
  map_smul' c s := by apply Subtype.ext; rfl

/-- A coordinate in the section-level calculation gives the actual
supported cohomology line, preserving real scalars. -/
def pointSupportHomologyEquivOfSupportCoordinate {X : TopCat.{0}} [T1Space X]
    (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r : ℤ)
    (D : SupportCoordinate I (⟨{z}ᶜ, isClosed_singleton.isOpen_compl⟩ : Opens X) ⊤ r) :
    (pointSupportComplex I z).homology r ≃ₗ[ℝ] ℝ := by
  let e := pointSupportCoordinateCyclesEquiv I z r
  apply pointSupportHomologyEquivOfCoordinate I z r (D.coord.comp e.toLinearMap)
    (D.surjective.comp e.surjective)
  intro s
  change D.coord (e s) = 0 ↔ _
  rw [D.exact]
  constructor
  · rintro ⟨t, ht, hdt⟩
    exact ⟨t, (pointSupport_iff_vanishes I z (r - 1) t).mpr ht, hdt⟩
  · rintro ⟨t, ht, hdt⟩
    exact ⟨t, (pointSupport_iff_vanishes I z (r - 1) t).mp ht, hdt⟩

/-- The coordinate-support vanishing theorem kills actual supported
cohomology outside the top degree. -/
theorem pointSupportHomology_isZero_of_vanishOff {X : TopCat.{0}} [T1Space X]
    (I : CochainComplex (RealSheaf X) ℤ) (z : X) (r d : ℤ) (hr : r ≠ d)
    (h : VanishOff I (⟨{z}ᶜ, isClosed_singleton.isOpen_compl⟩ : Opens X) d ⊤) :
    IsZero ((pointSupportComplex I z).homology r) := by
  apply pointSupportHomology_isZero_of_primitives
  intro s hs hsc
  have hsc' : IsCocycle I s := by
    intro q
    by_cases hq : r + 1 = q
    · subst hq
      exact hsc
    · exact d_shape hq s
  obtain ⟨t, ht, hdt⟩ := h (r - 1) r (by ring) hr s
    ((pointSupport_iff_vanishes I z r s).mp hs) hsc'
  exact ⟨t, (pointSupport_iff_vanishes I z (r - 1) t).mpr ht, hdt⟩

/-- Positive costalk degrees other than the Euclidean dimension vanish. -/
theorem euclideanCostalk_positive_vanishing (n : ℕ) (r : ℤ) (hr : 0 < r)
    (hne : r ≠ (n : ℤ)) :
    Subsingleton (pointCostalkHom (TopCat.of (EuclideanSpace ℝ (Fin n))) 0 r) := by
  let X := TopCat.of (EuclideanSpace ℝ (Fin n))
  let R := injectiveResolution (realConstant X)
  let p := (r - 1).toNat
  have hp : ((p + 1 : ℕ) : ℤ) = r := by dsimp [p]; omega
  have e : pointCostalkHom X 0 r ≃ₗ[ℝ]
      (pointSupportComplex R.cochainComplex 0).homology r := by
    rw [← hp]
    exact pointCostalkSupportLinearEquiv X 0 R p
  have hz := pointSupportHomology_isZero_of_vanishOff R.cochainComplex 0 r n hne
    (euclideanResolution_originCalculation n R).1
  letI : Subsingleton ((pointSupportComplex R.cochainComplex 0).homology r) :=
    ModuleCat.subsingleton_of_isZero hz
  exact e.toEquiv.subsingleton

/-- The Euclidean top costalk is an actual real line. -/
def euclideanCostalk_positive_line (n : ℕ) (hn : 0 < n) :
    pointCostalkHom (TopCat.of (EuclideanSpace ℝ (Fin n))) 0 (n : ℤ) ≃ₗ[ℝ] ℝ := by
  let X := TopCat.of (EuclideanSpace ℝ (Fin n))
  let R := injectiveResolution (realConstant X)
  let D := Classical.choice (euclideanResolution_originCalculation n R).2
  have hp : ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have e : pointCostalkHom X 0 (n : ℤ) ≃ₗ[ℝ]
      (pointSupportComplex R.cochainComplex 0).homology (n : ℤ) := by
    rw [← hp]
    exact pointCostalkSupportLinearEquiv X 0 R (n - 1)
  exact e.trans (pointSupportHomologyEquivOfSupportCoordinate R.cochainComplex 0 n D)

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
