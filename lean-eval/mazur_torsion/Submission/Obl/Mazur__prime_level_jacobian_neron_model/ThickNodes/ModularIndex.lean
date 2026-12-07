-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/ModularIndex.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.LevelStalks
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.TraitPicardBound
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularFunctions
import Submission.Obl.Mazur__prime_level_chart_albanese.CurveStalk
import Mathlib.RingTheory.WittVector.Complete
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open SemistablePicard
open scoped Submission.Lib.SplitToricReduction
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- One positive exponent, depending only on the level, extends every generic
line class of the modular curve over the Witt vectors of the geometric residue field. -/
theorem witt_picard_bound (p : ℕ) [Fact p.Prime] :
    ∃ n : ℕ, 0 < n ∧ ∀ L : Picard.Group (fiber p (FractionRing (wittRing p))).left,
      ∃ M : Picard.Group (fiber p (wittRing p)).left,
        Picard.pull (ModularAdicPicard.change p (algebraMap (wittRing p) (FractionRing (wittRing p)))) M = L^n := by
  let k := AlgebraicClosure (ZMod p)
  let R := wittRing p
  let K := FractionRing R
  let ρ : R →+* k := WittVector.constantCoeff
  have := modular_flat_fiber p R
  have := proper_fiber p R
  have := LocallyOfFiniteType.isLocallyNoetherian (fiber p R).hom
  obtain ⟨d,hd,H⟩ := good_model p
  obtain ⟨smooth,proper,integral⟩ := H K (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
  have := GeometricallyIntegral.isIntegral_of_subsingleton (fiber p K).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (fiber p K).hom
  have := QuasiCompact.compactSpace_of_compactSpace (fiber p K).hom
  have : AlgebraicGeometry.IsNoetherian (fiber p K).left := (AlgebraicGeometry.isNoetherian_iff _).mpr ⟨inferInstance,inferInstance⟩
  have := proper_fiber p k
  have := modular_geometric_reduced p k
  have h := level_crossing_locus p k
  exact trait_picard_bound (fiber p R).hom (modular_change_cartesian p (algebraMap R K))
    (modular_change_cartesian p ρ) (WittVector.constantCoeff_surjective p)
    (WittVector.irreducible p) WittVector.ker_constantCoeff
    (fun y ↦ (Submission.Obl.Mazur__prime_level_chart_albanese.valuationRing_stalk_of_smooth_curve
      (fiber p K).hom y).toPreValuationRing) (level_stalk_shape p k) h.1 h.2
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
