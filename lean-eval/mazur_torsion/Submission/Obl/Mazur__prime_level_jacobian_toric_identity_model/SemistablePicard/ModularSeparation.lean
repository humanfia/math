import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ComponentSections
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularFunctions
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve.ModularPencil
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothLevel
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Connected
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.SplitToricReduction Submission.Lib.CurvePicard
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open FrameSections BalancedSeparation
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev wittCurve := ArithmeticCurve.fiber p (wittRing p)
abbrev closedField := IsLocalRing.ResidueField (wittRing p)
abbrev closedMap := baseMap (wittRing p) (closedField p)
abbrev closedCurve := (wittCurve p ⊗ Over.mk (closedMap p)).left
local instance : IsAlgClosed (closedField p) :=
  Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
theorem reduced_closedCurve : IsReduced (closedCurve p) := by
  let k := closedField p
  let hπ := WittVector.irreducible p (k := AlgebraicClosure (ZMod p))
  let e : k ≃+* AlgebraicClosure (ZMod p) := (Ideal.quotEquivOfEq hπ.maximalIdeal_eq).trans WittVector.quotientPEquiv
  have : CharP k p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  let := ZMod.algebra k p
  have := modular_geometric_reduced p k
  exact isReduced_of_isOpenImmersion (ArithmeticCurve.iterated p (closedMap p)).hom.left
local instance closed_functions : IsIso (pullback.snd (wittCurve p).hom (closedMap p)).appTop :=
  modular_witt_functions p _ _ _ (IsPullback.of_hasPullback _ _) _
theorem preconnected_closedCurve : PreconnectedSpace (closedCurve p) := by
  let r := pullback.snd (wittCurve p).hom (closedMap p)
  let e := (asIso r.appTop).symm ≪≫ Scheme.ΓSpecIso (.of (closedField p))
  have : IsDomain Γ(closedCurve p,⊤) := e.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  exact preconnected_of_globalSections_domain _
variable (D : NodalPicardFunctor.FiberCondition (wittCurve p))
  (G : Grp (Over (Spec (.of (wittRing p)))))
  (e : yonedaGrp.obj G ≅ NodalPicardFunctor.functor (ArithmeticCurve.sectionOver p (wittRing p)) D)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
