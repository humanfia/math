-- Adapted from this LOT tree, o098/x0233 at 684c902, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/JacobianPoints.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.Comparison
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.Uniform
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularAdicPicard
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.PrimeEisensteinQuotient
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open ArithmeticCurve SemistablePicard ModularAdicPicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K]
private theorem smooth_rational : SmoothOfRelativeDimension 1 (fiber p ℚ).hom := by
  obtain ⟨d,hd,h⟩ := dimension_away p
  exact h ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
attribute [local instance] smooth_rational integral_generic proper_fiber fiberIntegral fiberNoetherian fiberLocallyNoetherian
attribute [local instance] smooth_geometric integral_geometric noetherian_geometric locally_noetherian_geometric
theorem degree_of_geometric_class [IsAlgClosed K] (u : Spec (.of K) ⟶ Spec (.of ℚ))
    (L : Picard.Group (pullback (fiber p ℚ).hom u)) (hL : L ∈ degreeZeroClasses (fiber p ℚ) u) :
    modularDegree p K (Picard.pull (iterated p u).inv.left L) = 1 := by
  have hu : u = Spec.algebraMap ℚ K := (Spec.map_preimage u).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _)))
  subst u
  let C := fiber p ℚ
  let t := Spec.algebraMap ℚ K
  let q := pullback.snd C.hom t
  let Q := (NodalCurve.modular_pencil p ℚ).baseChange (IsPullback.of_hasPullback C.hom t)
  let d := dvr_curve_point q
  let E := iterated p t
  obtain ⟨D,degreeD,hD⟩ := hL
  have zero : lineDegree d Q (fiberClass C t D) = 1 := by
    change (lineDegree d Q (lineClass d (.ofAdd ((Finsupp.domCongr (pointsEquiv C t)) D.toAdd)))).toAdd = 0
    rw [degree_lineClass]
    exact (DegreeClass.total_domCongr (pointsEquiv C t) D.toAdd).trans degreeD
  have same := degree_under_iso Q (NodalCurve.modular_pencil p K) E.inv.left E.inv.w L
  exact same.trans ((congrArg (lineDegree d Q) hD).symm.trans zero)
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
