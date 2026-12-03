import Submission.Obl.hs304_regular_ball_global_form_normalization.GradedComplexes
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Actual finite biproduct coordinates of a finite-support formal complex. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

local instance gradedCochainBiproducts : HasFiniteBiproducts (CochainComplex C ℤ) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The actual inclusion of one degree of a zero-differential complex. -/
def gradedSingleInclusion (V : ℤ → C) (r : ℤ) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) r).obj (V r) ⟶ gradedComplex V :=
  HomologicalComplex.mkHomFromSingle (𝟙 (V r)) (by
    intro s hrs
    simp [gradedComplex])

/-- The actual projection to one degree of a zero-differential complex. -/
def gradedSingleProjection (V : ℤ → C) (r : ℤ) :
    gradedComplex V ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) r).obj (V r) :=
  HomologicalComplex.mkHomToSingle (𝟙 (V r)) (by
    intro s hsr
    simp [gradedComplex])

/-- Inclusion followed by projection is the identity on that single degree. -/
theorem gradedSingle_self (V : ℤ → C) (r : ℤ) :
    gradedSingleInclusion V r ≫ gradedSingleProjection V r = 𝟙 _ := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, gradedSingleInclusion, gradedSingleProjection,
    HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.id_f]
  change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) r (V r)).hom ≫
    𝟙 (V r)) ≫ 𝟙 (V r) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) r (V r)).inv = _
  simp

/-- Different single degrees have zero cross-coordinate. -/
theorem gradedSingle_cross (V : ℤ → C) (r s : ℤ) (hrs : r ≠ s) :
    gradedSingleInclusion V r ≫ gradedSingleProjection V s = 0 := by
  apply HomologicalComplex.from_single_hom_ext
  exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) s (V s) r hrs).eq_of_tgt _ _

/-- Resolving the identity into the finitely many nonzero graded pieces. -/
theorem gradedSingle_resolution (V : ℤ → C) (S : Finset ℤ)
    (hV : ∀ r, r ∉ S → IsZero (V r)) :
    ∑ r : S, gradedSingleProjection V r ≫ gradedSingleInclusion V r =
      𝟙 (gradedComplex V) := by
  classical
  ext q
  change (HomologicalComplex.eval C (ComplexShape.up ℤ) q).map _ = _
  rw [Functor.map_sum]
  by_cases hq : q ∈ S
  · rw [Finset.sum_eq_single (⟨q, hq⟩ : S)]
    · simp [gradedSingleInclusion, gradedSingleProjection]
      rfl
    · intro r _ hr
      have hqr : q ≠ (r : ℤ) := by
        intro he
        apply hr
        exact Subtype.ext he.symm
      change _ ≫ (gradedSingleInclusion V r).f q = 0
      have hi : (gradedSingleInclusion V r).f q = 0 :=
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) r (V r) q hqr).eq_of_src _ _
      rw [hi, comp_zero]
    · simp
  · exact (hV q hq).eq_of_src _ _

/-- A finite-support graded complex is an actual finite biproduct of its
single-degree complexes, including the case of empty support. -/
def gradedBiproductIso (V : ℤ → C) (S : Finset ℤ)
    (hV : ∀ r, r ∉ S → IsZero (V r)) :
    (⨁ (fun r : S => (HomologicalComplex.single C (ComplexShape.up ℤ) r).obj (V r))) ≅
      gradedComplex V where
  hom := biproduct.desc (fun r => gradedSingleInclusion V r)
  inv := biproduct.lift (fun r => gradedSingleProjection V r)
  hom_inv_id := by
    classical
    apply biproduct.hom_ext'
    intro r
    apply biproduct.hom_ext
    intro s
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π]
    by_cases hrs : r = s
    · subst s
      simp [gradedSingle_self]
    · rw [gradedSingle_cross V r s (fun h => hrs (Subtype.ext h))]
      simp [biproduct.ι_π, hrs]
  inv_hom_id := by
    rw [biproduct.lift_desc]
    exact gradedSingle_resolution V S hV

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
