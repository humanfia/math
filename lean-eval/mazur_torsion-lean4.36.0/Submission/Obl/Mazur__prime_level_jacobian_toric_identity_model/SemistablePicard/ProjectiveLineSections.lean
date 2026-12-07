import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ProjectiveExtension
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BranchSections
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FinitePencilCharts
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilCoordinates
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GlobalFunctions
import Submission.Lib.ChartSmoothParameter.LocalParameter
-- Adapted from this tree, o097/x0223, SemistablePicard/ProjectiveLineSections.lean at e3ce46c.
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.CurvePicard CurveDivisors
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open LevelCrossings FrameSections
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem smooth_polynomial_chart {k : Type u} [Field k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (U : Y.Opens) (hU : IsAffineOpen U)
    (e : letI := openScalars s U; Γ(Y,U) ≃ₐ[k] k[X]) :
    SmoothOfRelativeDimension 1 (U.ι ≫ s) := by
  let := openScalars s U
  let v := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have hv : IsIso v := Scheme.Spec.map_isIso e.symm.toRingEquiv.toCommRingCatIso.hom.op
  have h : hU.fromSpec ≫ s = v ≫ Spec.algebraMap k k[X] := by
    rw [fromSpec_over_base s hU, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (e.symm.commutes x).symm))
  have h₁ : SmoothOfRelativeDimension 1 (hU.fromSpec ≫ s) := h ▸
    IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1)
      (Submission.Lib.ChartSmoothParameter.smooth_polynomial_line k) v
  rw [← hU.isoSpec_hom_fromSpec,Category.assoc]
  exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) h₁ _
variable (k : Type u) [Field k]
/-- The structure morphism of the marked projective line has relative dimension one. -/
theorem projective_line_smooth : SmoothOfRelativeDimension 1 (projectiveLine k).hom := by
  let U := coordOpen k
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) U
  · apply top_unique
    rw [← PencilCoordinates.cover k]
    exact sup_le (le_iSup U 1) (le_iSup U 0)
  · intro i
    fin_cases i
    · exact smooth_polynomial_chart _ _ (coordAffine k 0) (finiteLineSections k)
    · exact smooth_polynomial_chart _ _ (coordAffine k 1) (PencilCoordinates.algSections₁ k)
theorem projective_line_noetherian : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := by
  have := projective_line_smooth k
  have := SmoothOfRelativeDimension.smooth 1 (projectiveLine k).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveLine k).hom
  exact {}
/-- The identity realizes the projective line as a finite flat pencil. -/
def projectiveLinePencil : PencilCover (projectiveLine k).hom := by
  change PencilCover (structureMap k)
  exact (Category.id_comp (structureMap k)) ▸ coverOfFiniteFlat (𝟙 (Proj (grading k)))
/-- A rational section of the affine line, with value t. -/
def valueMap (t : k) : Over.mk (𝟙 (Spec (.of k))) ⟶ polynomialLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))) (by
    change _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => Polynomial.eval_C)))
theorem valueMap_injective : Function.Injective (valueMap k) := by
  intro a b h
  have h₁ := Spec.map_injective (congrArg Over.Hom.left h)
  exact (Polynomial.eval_X (x := a)).symm.trans
    ((congrArg (fun f : CommRingCat.of k[X] ⟶ CommRingCat.of k => f X) h₁).trans Polynomial.eval_X)
theorem projective_line_scalar : IsIso (projectiveLine k).hom.appTop := by
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  let a := valueMap k 0 ≫ lineInclusion k
  exact GlobalFunctions.isIso_of_section _ a.left a.w
variable [IsAlgClosed k]
local instance : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
local instance : SmoothOfRelativeDimension 1 (projectiveLine k).hom := projective_line_smooth k
/-- Finite rational coordinates give distinct points of the geometric curve. -/
def linePoint (x : k) : Point (projectiveLine k).left :=
  let a := valueMap k x ≫ lineInclusion k
  geometricCurvePoints (projectiveLine k).hom ⟨a.left,a.w⟩
theorem linePoint_injective : Function.Injective (linePoint k) := by
  intro x y h
  have h' := (geometricCurvePoints (projectiveLine k).hom).injective h
  have he := congrArg Subtype.val h'
  have : IsOpenImmersion (lineInclusion k).left := openImmersion_affineChart k
  apply valueMap_injective k
  apply Over.OverMorphism.ext
  exact (cancel_mono (lineInclusion k).left).mp he
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
