-- Adapted from this LOT tree, o098/x0233 at 684c902, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/ModularDegree.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.GeometricDegree
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.CuspMultidegree
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve.ModularPencil
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SemistablePicard.SpecializationDegree
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularFunctions
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.CurvePicardDiagonal
open Submission.Lib.GeometricDivisors Submission.Lib.AbelFiberDegree
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedProjectiveLine LevelCrossings IntegralCusps
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
local instance smooth_geometric : SmoothOfRelativeDimension 1 (fiber p K).hom := by
  obtain ⟨d,hd,h⟩ := dimension_away p
  exact h K (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
local instance integral_geometric : IsIntegral (fiber p K).left := by
  let t := Spec.algebraMap ℚ K
  have : IsIntegral ((Over.pullback t).obj (fiber p ℚ)).left :=
    pullback_of_geometrically (integral_generic p).geometrically_isIntegral K t
  exact IsIntegral.of_isIso (iterated p t).hom.left
local instance locally_noetherian_geometric : IsLocallyNoetherian (fiber p K).left := by
  have := SmoothOfRelativeDimension.smooth 1 (fiber p K).hom
  exact LocallyOfFiniteType.isLocallyNoetherian (fiber p K).hom
local instance noetherian_geometric : AlgebraicGeometry.IsNoetherian (fiber p K).left := by
  have := proper_fiber p K
  have := QuasiCompact.compactSpace_of_compactSpace (fiber p K).hom
  exact {}
def modularDegree : Picard.Group (fiber p K).left →* Multiplicative ℤ :=
  lineDegree (dvr_curve_point (fiber p K).hom) (NodalCurve.modular_pencil p K)
theorem modularDegree_divisor (D : Point (fiber p K).left →₀ ℤ) :
    (modularDegree p K (lineClass (dvr_curve_point (fiber p K).hom) (.ofAdd D))).toAdd =
      OrderedDivisor.degree D :=
  degree_lineClass _ _ D
/-- Across an integral coefficient ring the degree on a geometric generic
fiber vanishes for every line whose restriction to one field fiber is torsion. -/
theorem degree_zero_from_torsion {R k : Type} [CommRing R] [IsDomain R] [Field k]
    (sp : R →+* k) (g : R →+* K) (L : Picard.Group (fiber p R).left)
    (hL : IsOfFinOrder (Picard.pull (SemistablePicard.ModularAdicPicard.change p sp) L)) :
    modularDegree p K (Picard.pull (SemistablePicard.ModularAdicPicard.change p g) L) = 1 := by
  let := sp.toAlgebra
  let := g.toAlgebra
  obtain ⟨D,hD⟩ := lineClass_surjective (dvr_curve_point (fiber p K).hom)
    (Picard.pull (SemistablePicard.ModularAdicPicard.change p g) L)
  have h := SemistablePicard.SpecializationDegree.divisor_degree_zero
    (R := R) (k := k) (K := K) (SemistablePicard.modular_change_cartesian p sp)
    (SemistablePicard.modular_change_cartesian p g) (NodalCurve.modular_pencil p R) L hL D.toAdd hD
  exact (congrArg (modularDegree p K) hD).symm.trans ((modularDegree_divisor p K D.toAdd).trans h)
attribute [local instance] ArithmeticCurve.integral
theorem degree_section (s : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p) (E : EffectiveEquations (model p).left)
    (hE : ∀ y, stalkIdeal s.left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)}) :
    modularDegree p K (Picard.pull (fiberProjection p K) E.lineClass) = Multiplicative.ofAdd 1 := by
  have : IsProper (model p).hom := proper_structure p
  have := proper_fiber p K
  let q := pullSection (scalarMap ℤ K) s
  have : IsClosedImmersion q.left := isClosedImmersion_of_comp_eq_id (fiber p K).hom q.left q.w
  let x := geometricCurvePoints (fiber p K).hom ⟨q.left,q.w⟩
  have he := pull_eq_pointClass (Z := (fiber p K).left) E (fiberProjection p K) s.left.ker hE q.left
    (SectionEquations.section_baseChange s (scalarMap ℤ K)) x rfl (dvr_curve_point (fiber p K).hom)
  refine (congrArg (modularDegree p K) he).trans ?_
  change (modularDegree p K _).toAdd = 1
  rw [modularDegree_divisor]
  simp [OrderedDivisor.degree]
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
