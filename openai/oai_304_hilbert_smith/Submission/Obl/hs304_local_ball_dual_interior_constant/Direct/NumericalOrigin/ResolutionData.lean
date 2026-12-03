-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/ResolutionData.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ResolutionData.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.EuclideanAcyclic
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.ZeroCocycles
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology.Orthants

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf
open Submission.Obl.hs304_compact_source_bounded
open ConstantAcyclic LocalCohomology

noncomputable section

local instance resolutionSectionAdditive (X : TopCat.{0}) (V : Opens X) :
    (coefficientSectionFunctor ℝ X V).Additive where
  map_add := by intros; rfl

/-- The integer extension of an injective resolution has no sections in
negative degrees. -/
theorem resolutionSections_negative {X : TopCat.{0}}
    (R : InjectiveResolution (realConstant X)) (q : ℤ) (hq : q < 0)
    (V : Opens X) (s : (R.cochainComplex.X q).obj.obj (op V)) : s = 0 := by
  have hz := R.cochainComplex.isZero_of_isStrictlyGE 0 q hq
  have hs := (coefficientSectionFunctor ℝ X V).map_isZero hz
  letI : Subsingleton ((R.cochainComplex.X q).obj.obj (op V)) :=
    ModuleCat.subsingleton_of_isZero hs
  exact Subsingleton.elim _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

lemma convex_of_coordinateImage (e : E ≃L[ℝ] (Fin N → ℝ)) (V : Opens E)
    (hV : Convex ℝ (e '' (V : Set E))) : Convex ℝ (V : Set E) := by
  have h := hV.linear_preimage e.toLinearMap
  change Convex ℝ (e ⁻¹' (e '' (V : Set E))) at h
  rwa [Set.preimage_image_eq _ e.injective] at h

/-- The scalar coordinate at the start of support induction is an actual
zero-cocycle coordinate; its kernel consists exactly of the zero boundaries. -/
def resolutionZeroSupportCoordinate {X : TopCat.{0}}
    (R : InjectiveResolution (realConstant X)) (V : Opens X)
    [PreconnectedSpace V] (v : V) : SupportCoordinate R.cochainComplex ⊥ V 0 := by
  let e : supportedCocycles R.cochainComplex ⊥ V 0 ≃ₗ[ℝ]
      zeroCocycleModule R.cochainComplex V := {
    toFun := fun s => ⟨s.val, s.property.2⟩
    invFun := fun s => ⟨s.val, vanishesOn_of_le (inf_bot_eq V), s.property⟩
    left_inv := by intro s; rfl
    right_inv := by intro s; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let f := e.trans (zeroCocycleScalarEquiv R V v)
  refine { coord := f.toLinearMap, surjective := f.surjective, exact := ?_ }
  intro s
  constructor
  · intro hs
    have hs0 : s = 0 := f.injective (hs.trans f.map_zero.symm)
    refine ⟨0, vanishesOn_zero, ?_⟩
    rw [hs0]
    exact map_zero _
  · rintro ⟨t, ht, hdt⟩
    have ht0 : t = 0 := resolutionSections_negative R _ (by norm_num) V t
    have hs0 : s = 0 := by
      apply Subtype.ext
      rw [ht0, map_zero] at hdt
      exact hdt.symm
    change f s = 0
    rw [hs0, map_zero]

/-- All hypotheses of the coordinate support induction hold for an actual
constant-sheaf injective resolution in finite-dimensional real coordinates. -/
theorem resolutionConvexComplexData [ProperSpace E]
    (e : E ≃L[ℝ] (Fin N → ℝ))
    (R : InjectiveResolution (realConstant (TopCat.of E))) :
    ConvexComplexData R.cochainComplex e.toHomeomorph where
  flasque q := injective_moduleSheaf_isFlasque _
  negative := resolutionSections_negative R
  acyclic V hV p q hpq hq s hs :=
    constantResolution_convexOpen_primitive R e.toLinearMap e.continuous e.injective
      V (convex_of_coordinateImage e V hV) hpq (by omega) s hs
  zero_injective V V' h hV hne hV' hne' s hs hz := by
    letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp
      (convex_of_coordinateImage e V hV).isPreconnected
    exact ConstantAcyclic.zeroCocycle_restrict_injective R V V' h
      ⟨hne'.choose, hne'.choose_spec⟩ s hs hz
  zero_surjective V V' h hV hne hV' hne' s hs := by
    letI : PreconnectedSpace V' := isPreconnected_iff_preconnectedSpace.mp
      (convex_of_coordinateImage e V' hV').isPreconnected
    exact ConstantAcyclic.zeroCocycle_restrict_surjective R V V' h
      ⟨hne'.choose, hne'.choose_spec⟩ s hs
  zero_coordinate V hV hne := by
    letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp
      (convex_of_coordinateImage e V hV).isPreconnected
    exact ⟨resolutionZeroSupportCoordinate R V ⟨hne.choose, hne.choose_spec⟩⟩

/-- Section-level local cohomology at the actual Euclidean origin,
including the real scalar coordinate in the top degree. -/
theorem euclideanResolution_originCalculation (n : ℕ)
    (R : InjectiveResolution (realConstant (TopCat.of (EuclideanSpace ℝ (Fin n))))) :
    let O : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨{(0 : EuclideanSpace ℝ (Fin n))}ᶜ, isClosed_singleton.isOpen_compl⟩
    VanishOff R.cochainComplex O (n : ℤ) ⊤ ∧
      Nonempty (SupportCoordinate R.cochainComplex O ⊤ (n : ℤ)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have h := coordinateSupportCalculation
    (K := TopCat.of (EuclideanSpace ℝ (Fin n))) (I := R.cochainComplex)
    e.toHomeomorph (resolutionConvexComplexData e R)
  have hO : coordOpens
      (positiveHalf (K := TopCat.of (EuclideanSpace ℝ (Fin n))) e.toHomeomorph)
      (negativeHalf (K := TopCat.of (EuclideanSpace ℝ (Fin n))) e.toHomeomorph) n =
      (⟨{(0 : EuclideanSpace ℝ (Fin n))}ᶜ, isClosed_singleton.isOpen_compl⟩ :
        Opens (EuclideanSpace ℝ (Fin n))) := by
    apply Opens.ext
    change (coordOpens
      (positiveHalf (K := TopCat.of (EuclideanSpace ℝ (Fin n))) e.toHomeomorph)
      (negativeHalf (K := TopCat.of (EuclideanSpace ℝ (Fin n))) e.toHomeomorph) n :
        Set (EuclideanSpace ℝ (Fin n))) = {(0 : EuclideanSpace ℝ (Fin n))}ᶜ
    have he0 : e.toHomeomorph.symm 0 = 0 := e.symm.map_zero
    simpa only [he0] using
      coordOpens_top (K := TopCat.of (EuclideanSpace ℝ (Fin n))) e.toHomeomorph
  rwa [hO] at h

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
