-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/LevelCrossings/CuspMultidegree.lean.
-- Adapted from this tree, o097/x0221, NodalCurve/CuspMultidegree.lean at 8059307.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.CuspComponents
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ComponentClosure
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.GenericCuspClass
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineSections
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedProjectiveLine
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k] [IsAlgClosed k]
local instance : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
local instance : SmoothOfRelativeDimension 1 (projectiveLine k).hom := SemistablePicard.projective_line_smooth k
local instance : IsLocallyNoetherian (projectiveLine k).left := by
  have := SmoothOfRelativeDimension.smooth 1 (projectiveLine k).hom
  exact LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
local instance : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := by
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveLine k).hom
  exact {}
def infinityDivisor : CurveDivisors.Point (projectiveLine k).left :=
  geometricCurvePoints (projectiveLine k).hom ⟨(lineInfinity k).left,(lineInfinity k).w⟩
def infinityClass : Picard.Group (projectiveLine k).left :=
  CurveDivisors.lineClass (dvr_curve_point (projectiveLine k).hom) (.ofAdd (Finsupp.single (infinityDivisor k) 1))
variable (p : ℕ) [Fact p.Prime]
attribute [local instance] integral proper_fiber
abbrev fiberProjection (R : Type) [CommRing R] := pullback.fst (model p).hom (scalarMap ℤ R)
/-- Restrict a Cartier section divisor to a closed component containing its
specialization. The reduced point has multiplicity one, by base change of ideals. -/
private theorem on_branch (a : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p)
    (E : EffectiveEquations (model p).left)
    (hE : ∀ y, stalkIdeal a.left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)})
    (b : projectiveLine k ⟶ fiber p k) [IsClosedImmersion b.left]
    (hb : lineInfinity k ≫ b = pullSection (scalarMap ℤ k) a) :
    Picard.pull (b.left ≫ fiberProjection p k) E.lineClass = infinityClass k := by
  have : IsProper (model p).hom := proper_structure p
  let c := pullSection (scalarMap ℤ k) a
  let q := (lineInfinity k).left
  have : IsClosedImmersion c.left := isClosedImmersion_of_comp_eq_id (fiber p k).hom c.left c.w
  have : IsClosedImmersion q := isClosedImmersion_of_comp_eq_id (projectiveLine k).hom q (lineInfinity k).w
  have H : IsPullback q (𝟙 _) b.left c.left :=
    IsPullback.of_vert_isIso_mono ⟨(congrArg Over.Hom.left hb).trans (Category.id_comp _).symm⟩
  have hI : a.left.ker.comap (b.left ≫ fiberProjection p k) = q.ker := by
    rw [Scheme.IdealSheafData.comap_comp,SectionEquations.section_baseChange]
    exact ker_comap_of_isPullback H
  exact pull_eq_pointClass E _ _ hE q hI (infinityDivisor k) rfl _
/-- Restriction to a component disjoint from the section gives the unit class. -/
private theorem off_branch (a : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p)
    (E : EffectiveEquations (model p).left)
    (hE : ∀ y, stalkIdeal a.left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)})
    (b : projectiveLine k ⟶ fiber p k)
    (hpre : ∀ x, b.left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left)
    (hout : (pullSection (scalarMap ℤ k) a).left (IsLocalRing.closedPoint k) ∉ chartOpen p k 0)
    (hb : lineInfinity k ≫ b ≠ pullSection (scalarMap ℤ k) a) :
    Picard.pull (b.left ≫ fiberProjection p k) E.lineClass = 1 := by
  have : IsProper (model p).hom := proper_structure p
  let c := pullSection (scalarMap ℤ k) a
  let q := c.left (IsLocalRing.closedPoint k)
  let g := b.left ≫ fiberProjection p k
  have : IsClosedImmersion c.left := isClosedImmersion_of_comp_eq_id (fiber p k).hom c.left c.w
  change q ∉ chartOpen p k 0 at hout
  have hmiss (x : (projectiveLine k).left) : b.left x ≠ q := by
    intro hx
    have he := eq_lineInfinity k (fun h ↦ hout (hx ▸ (hpre x).mpr h))
    exact hb (Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (fiber p k).hom
      (lineInfinity k ≫ b).w c.w ((congrArg b.left he).symm.trans hx)))
  have hsupport (x : (projectiveLine k).left) : x ∉ (a.left.ker.comap g).support := by
    rw [Scheme.IdealSheafData.comap_comp,SectionEquations.section_baseChange]
    change x ∉ ((c.left.ker.comap b.left).support : Set _)
    rw [Scheme.IdealSheafData.support_comap]
    change b.left x ∉ (c.left.ker.support : Set (fiber p k).left)
    rw [support_point_ker]
    exact hmiss x
  have unit (x : (projectiveLine k).left) :
      IsUnit (g.stalkMap x ((model p).left.presheaf.germ _ _ (E.mem (g x)) (E.sectionAt (g x)))) := by
    apply Ideal.span_singleton_eq_top.mp
    have h := stalkIdeal_eq_top (hsupport x)
    rwa [stalkIdeal_comap,hE,Ideal.map_span,Set.image_singleton] at h
  let hd := dvr_curve_point (projectiveLine k).hom
  refine (E.pull_eq_lineClass g hd 0 ?_ ?_).trans ((CurveDivisors.lineClass hd).map_one)
  · exact Scheme.algebraMap_functionField_ne_zero (unit _).ne_zero
  · intro z
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (unit z.val)
/-- Each integral cusp supplies a degree-one class on its own component
and a trivial class on the other, for the same orientation of the pair. -/
theorem separate_cusp_restrictions (E F : EffectiveEquations (model p).left)
    (hE : ∀ y, stalkIdeal (cusp p).left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)})
    (hF : ∀ y, stalkIdeal (zeroSection p).left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (F.mem y) (F.sectionAt y)})
    (b : Bool → (projectiveLine k ⟶ fiber p k)) [∀ s, IsClosedImmersion (b s).left]
    (pre : ∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left)
    (cover : ∀ x, ∃ s, x ∈ Set.range (b s).left) :
    ∃ a : Bool,
      Picard.pull ((b a).left ≫ fiberProjection p k) E.lineClass = infinityClass k ∧
      Picard.pull ((b (!a)).left ≫ fiberProjection p k) F.lineClass = infinityClass k ∧
      Picard.pull ((b a).left ≫ fiberProjection p k) F.lineClass = 1 ∧
      Picard.pull ((b (!a)).left ≫ fiberProjection p k) E.lineClass = 1 := by
  obtain ⟨a,hi,hz⟩ := opposite_branches k p b pre cover
  have h₁ := on_branch k p (cusp p) E hE (b a) hi
  have h₂ := on_branch k p (zeroSection p) F hF (b (!a)) hz
  have h₃ := off_branch k p (zeroSection p) F hF (b a) (pre a) (zero_outside k p _)
    (fun h ↦ distinct_fiber p k (h.symm.trans hi))
  have h₄ := off_branch k p (cusp p) E hE (b (!a)) (pre (!a)) (infinity_outside k p _)
    (fun h ↦ distinct_fiber p k (hz.symm.trans h))
  exact ⟨a,h₁,h₂,h₃,h₄⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
