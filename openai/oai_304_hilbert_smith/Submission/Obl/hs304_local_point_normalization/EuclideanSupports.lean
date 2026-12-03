import Submission.Obl.hs304_local_point_normalization.EuclideanAcyclic
import Submission.Obl.hs304_local_point_normalization.ResolutionZero
import Submission.Obl.hs304_local_point_normalization.SupportCalc.Orthants

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Obl.hs304_compact_source_bounded
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- Negative terms of an extended injective resolution have only the zero section. -/
theorem resolution_negative_section {X : TopCat.{0}} {F : RealSheaf X}
    (R : InjectiveResolution F) (q : ℤ) (hq : q < 0) (V : Opens X)
    (s : (R.cochainComplex.X q).obj.obj (op V)) : s = 0 := by
  have hz := CochainComplex.isZero_of_isStrictlyGE R.cochainComplex 0 q hq
  have hi : (𝟙 (R.cochainComplex.X q)) = 0 := hz.eq_of_src _ _
  exact congrArg (fun f : R.cochainComplex.X q ⟶ R.cochainComplex.X q =>
    f.hom.app (op V) s) hi

/-- The constant resolution supplies the initial scalar coordinate for
the coordinate-support induction. -/
def constantResolution_baseCoordinate {X : TopCat.{0}}
    (R : InjectiveResolution (realConstant X)) (V : Opens X)
    [PreconnectedSpace V] (v : V) :
    SupportCalc.SupportCoordinate R.cochainComplex ⊥ V 0 := by
  let e : SupportCalc.supportedCocycles R.cochainComplex ⊥ V 0 ≃ₗ[ℝ]
      zeroCocycleModule R.cochainComplex V :=
    { toFun := fun s => ⟨s.val, s.property.2⟩
      invFun := fun s => ⟨s.val, SupportCalc.vanishesOn_of_le (by simp), s.property⟩
      left_inv := fun s => rfl
      right_inv := fun s => rfl
      map_add' := fun s t => rfl
      map_smul' := fun c s => rfl }
  let f := e.trans (zeroCocycleScalarEquiv R V v)
  refine ⟨f.toLinearMap, f.surjective, ?_⟩
  intro s
  constructor
  · intro hs
    have hs0 : s = 0 := f.injective (hs.trans (map_zero f).symm)
    refine ⟨0, SupportCalc.vanishesOn_zero, ?_⟩
    rw [map_zero, hs0]
    rfl
  · rintro ⟨t, _, ht⟩
    have ht0 := resolution_negative_section R (0 - 1) (by omega) V t
    have hs0 : s = 0 := Subtype.ext (by rw [← ht, ht0, map_zero]; rfl)
    rw [hs0, map_zero]

/-- Every input of the coordinate-support computation holds for an
actual constant-sheaf injective resolution on finite-coordinate space. -/
def constantResolution_convexComplexData (N : ℕ)
    (R : InjectiveResolution (realConstant (TopCat.of (Fin N → ℝ)))) :
    SupportCalc.ConvexComplexData R.cochainComplex
      (Homeomorph.refl (Fin N → ℝ)) where
  flasque n := injective_moduleSheaf_isFlasque _
  negative q hq V s := resolution_negative_section R q hq V s
  acyclic V hc p q hpq hq s hs :=
    constantResolution_convexOpen_primitive R (LinearMap.id :
      (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) continuous_id Function.injective_id
      V (by simpa using hc) hpq (by omega) s hs
  zero_injective V V' h hc hne hc' hne' s hs hz := by
    have hpc : _root_.IsPreconnected (V : Set (Fin N → ℝ)) :=
      (show Convex ℝ (V : Set (Fin N → ℝ)) by simpa using hc).isPreconnected
    letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hpc
    obtain ⟨v, hv⟩ := hne'
    exact zeroCocycle_restrict_injective R V V' h ⟨v, hv⟩ s hs hz
  zero_surjective V V' h hc hne hc' hne' s hs := by
    have hpc : _root_.IsPreconnected (V' : Set (Fin N → ℝ)) :=
      (show Convex ℝ (V' : Set (Fin N → ℝ)) by simpa using hc').isPreconnected
    letI : PreconnectedSpace V' := isPreconnected_iff_preconnectedSpace.mp hpc
    obtain ⟨v, hv⟩ := hne'
    exact zeroCocycle_restrict_surjective R V V' h ⟨v, hv⟩ s hs
  zero_coordinate V hc hne := by
    have hpc : _root_.IsPreconnected (V : Set (Fin N → ℝ)) :=
      (show Convex ℝ (V : Set (Fin N → ℝ)) by simpa using hc).isPreconnected
    letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hpc
    obtain ⟨v, hv⟩ := hne
    exact ⟨constantResolution_baseCoordinate R V ⟨v, hv⟩⟩

end

end Submission.Obl.hs304_local_point_normalization
