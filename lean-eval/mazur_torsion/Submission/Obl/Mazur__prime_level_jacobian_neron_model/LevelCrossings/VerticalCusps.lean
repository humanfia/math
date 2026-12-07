-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/LevelCrossings/VerticalCusps.lean.
-- Adapted from this tree, o097/x0221, NodalCurve/VerticalCusps.lean at 8059307.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.CuspDivisors
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFibers
import Submission.Obl.Mazur__prime_cusp_difference_multiple_principal
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.GeometricDivisors Submission.Lib.CuspidalTorsion
open Submission.Lib.CuspDivisorFiber (pullSection_fst)
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedProjectiveLine
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {S T : Scheme.{u}}
abbrev overPoint {C : Over T} (s : Over.mk (𝟙 T) ⟶ C)
    {k : Type u} [Field k] (t : Spec (.of k) ⟶ T) : Over.mk t ⟶ C :=
  Over.homMk (t ≫ s.left) (by rw [Category.assoc, s.w]; exact Category.comp_id _)
/-- On each smooth geometric curve obtained by two base changes, the
Cartier equations of a section give the reduced point with multiplicity one. -/
theorem section_pointClass {X : Over S} [IsIntegral X.left] [IsSeparated X.hom]
    (s : Over.mk (𝟙 S) ⟶ X) (E : EffectiveEquations X.left)
    (hE : ∀ x, stalkIdeal s.left.ker x =
      Ideal.span {X.left.presheaf.germ _ x (E.mem x) (E.sectionAt x)})
    (j : T ⟶ S)
    [GeometricallyIntegral ((Over.pullback j).obj X).hom] [SmoothOfRelativeDimension 1 ((Over.pullback j).obj X).hom]
    [IsProper ((Over.pullback j).obj X).hom] {k : Type u} [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ T) :
    Picard.pull (pullback.fst (pullback.snd X.hom j) t ≫ pullback.fst X.hom j) E.lineClass =
      fiberClass ((Over.pullback j).obj X) t (.ofAdd (Finsupp.single (overPoint (pullSection j s) t) 1)) := by
  let C := (Over.pullback j).obj X
  let a := pullSection j s
  let x := overPoint a t
  let f := pullback.fst C.hom t ≫ pullback.fst X.hom j
  let q := (pullSection t a).left
  let Z := pullback C.hom t
  have hq : q = (fiberPointEquiv C t x).val := by
    apply pullback.hom_ext
    · exact (pullSection_fst t a).trans (pullback.lift_fst ..).symm
    · exact (pullSection t a).w.trans (fiberPointEquiv C t x).property.symm
  have : IsIntegral Z := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
  have : Smooth (pullback.snd C.hom t) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd C.hom t)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (pullback.snd C.hom t)
  have : AlgebraicGeometry.IsNoetherian Z := {}
  have : IsClosedImmersion q := isClosedImmersion_of_comp_eq_id (pullback.snd C.hom t) q (pullSection t a).w
  have v : s.left.ker.comap f = q.ker := by
    rw [Scheme.IdealSheafData.comap_comp, SectionEquations.section_baseChange,
      SectionEquations.section_baseChange]
  change Picard.pull f E.lineClass = CurveDivisors.lineClass (dvr_curve_point (pullback.snd C.hom t))
    (.ofAdd ((Finsupp.domCongr (M := ℤ) (pointsEquiv C t)) (Finsupp.single x 1)))
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
  exact pull_eq_pointClass E f _ hE q v _ (hq ▸ rfl) _
variable (p : ℕ) [Fact p.Prime]
private theorem smooth_generic : SmoothOfRelativeDimension 1 (fiber p ℚ).hom := by
  obtain ⟨d,hd,hs⟩ := dimension_away p
  exact hs ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
attribute [local instance] smooth_generic integral_generic proper_fiber integral
/-- A positive multiple of the difference of the integral cusp divisors
restricts to the trivial class on the geometric generic fiber. -/
theorem vertical_geometric (E F : EffectiveEquations (model p).left)
    (hE : ∀ y, stalkIdeal (cusp p).left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)})
    (hF : ∀ y, stalkIdeal (zeroSection p).left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (F.mem y) (F.sectionAt y)}) :
    Picard.pull (pullback.fst (fiber p ℚ).hom (geometricPoint ℚ) ≫
      pullback.fst (model p).hom (scalarMap ℤ ℚ)) ((E.lineClass / F.lineClass) ^ (p - 1)) = 1 := by
  have : IsProper (model p).hom := proper_structure p
  let C := fiber p ℚ
  let j := geometricPoint ℚ
  let g := pullback.fst C.hom j ≫ pullback.fst (model p).hom (scalarMap ℤ ℚ)
  have single (s : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p) (A : EffectiveEquations (model p).left)
      (hA : ∀ y, stalkIdeal s.left.ker y = Ideal.span {(model p).left.presheaf.germ _ y (A.mem y) (A.sectionAt y)}) :
      Picard.pull g A.lineClass = fiberClass C j (.ofAdd (Finsupp.single
        (geometric (pullSection (scalarMap ℤ ℚ) s)) 1)) := by
    have : GeometricallyIntegral ((Over.pullback (scalarMap ℤ ℚ)).obj (model p)).hom := integral_generic p
    have : SmoothOfRelativeDimension 1 ((Over.pullback (scalarMap ℤ ℚ)).obj (model p)).hom := smooth_generic p
    have : IsProper ((Over.pullback (scalarMap ℤ ℚ)).obj (model p)).hom := proper_fiber p ℚ
    exact section_pointClass s A hA (scalarMap ℤ ℚ) j
  have z := (fiberClass_eq_one_iff C ((p - 1) • cuspDifference p (rationalInclusion p))).2
    (Submission.Mazur.prime_cusp_difference_multiple_principal p C _ (rational_open p))
  change fiberClass C j (.ofAdd ((p - 1) • (Finsupp.single (geometric (_ ≫ rationalInclusion p)) 1 -
    Finsupp.single (geometric (_ ≫ rationalInclusion p)) 1))) = 1 at z
  rw [rational_cusp,rational_zero] at z
  change Picard.pull g _ = 1
  rw [map_pow,map_div,single _ E hE,single _ F hF,← map_div,← map_pow]
  exact z
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
