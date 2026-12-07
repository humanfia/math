import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.AdicThickenings
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticDimension
import Submission.Lib.SplitToricReduction
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularAdicPicard
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Lib.PrimeChartGenericFiber AdicThickenings
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ)
/-- The fiber morphism on the integral modular curve is functorial in the coefficient ring. -/
def change {R S : Type} [CommRing R] [CommRing S] (q : R →+* S) :
    (ArithmeticCurve.fiber p S).left ⟶ (ArithmeticCurve.fiber p R).left :=
  fiberMap (ArithmeticCurve.model p).hom (Spec.map (CommRingCat.ofHom q)) (specZIsTerminal.hom_ext _ _)
theorem change_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (q : R →+* S) (r : S →+* T) :
    change p r ≫ change p q = change p (r.comp q) := by
  apply pullback.hom_ext
  · simp only [change, fiberMap, Category.assoc, pullback.lift_fst]
  · simp only [change, fiberMap, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Spec.map_comp]
    rfl
variable [Fact p.Prime]
private abbrev base (n : ℕ) := Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction.scalarMap ℤ (stageRing (wittRing p) p n)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularAdicPicard
