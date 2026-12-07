import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ModularCondition
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardBaseChange
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ)
private def integerFiberMap {B : Type} [CommRing B] (t : Spec (.of B) ⟶ Spec (.of ℤ)) :
    (fiber p B).left ⟶ pullback (model p).hom t :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (specZIsTerminal.hom_ext _ _)
private theorem iterated_integer_map {A B : Type} [CommRing A] [CommRing B]
    (t : Spec (.of B) ⟶ Spec (.of A)) :
    (iterated p t).inv.left ≫ (fiberIso (scalarMap ℤ A) (model p) (Over.mk t)).hom =
      integerFiberMap p (t ≫ scalarMap ℤ A) := by
  apply pullback.hom_ext
  · exact (Category.assoc ..).trans (((iterated p t).inv.left ≫=
      pullbackLeftPullbackSndIso_hom_fst (model p).hom (scalarMap ℤ A) t).trans
      ((iterated_inv_fst p t).trans (pullback.lift_fst ..).symm))
  · exact (Category.assoc ..).trans (((iterated p t).inv.left ≫=
      pullbackLeftPullbackSndIso_hom_snd (model p).hom (scalarMap ℤ A) t).trans
      ((iterated p t).inv.w.trans (pullback.lift_snd ..).symm))
variable [Fact p.Prime]
private theorem rationalSmooth : SmoothOfRelativeDimension 1 (fiber p ℚ).hom := by
  obtain ⟨d,hd,h⟩ := dimension_away p
  exact h ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
attribute [local instance] rationalSmooth integral_generic proper_fiber
private theorem degree_of_integer_condition {B : Type} [Field B] [IsAlgClosed B]
    (u : Spec (.of B) ⟶ Spec (.of ℚ)) (v : Spec (.of B) ⟶ Spec (.of ℤ))
    (L : Picard.Group (pullback (model p).hom v)) (h : L ∈ integralCondition p B v) :
    Picard.pull ((iterated p u).hom.left ≫ integerFiberMap p v) L ∈ degreeZeroClasses (fiber p ℚ) u := by
  obtain rfl : v = u ≫ scalarMap ℤ ℚ := over_int _ _
  rw [rational_cond] at h
  change Picard.pull (fiberIso (scalarMap ℤ ℚ) (model p) (Over.mk u)).hom L ∈ degreeZeroClasses (fiber p ℚ) u at h
  have iden : (iterated p u).hom.left ≫ integerFiberMap p (u ≫ scalarMap ℤ ℚ) =
      (fiberIso (scalarMap ℤ ℚ) (model p) (Over.mk u)).hom := by
    rw [← iterated_integer_map, ← Category.assoc, ← Over.comp_left, Iso.hom_inv_id,
      Over.id_left, Category.id_comp]
  rwa [iden]
/-- Membership in the Witt subgroup implies degree zero on the rational
model under the canonical comparison of the two geometric fibers. -/
theorem degree_of_witt_condition {B : Type} [Field B] [IsAlgClosed B]
    (u : Spec (.of B) ⟶ Spec (.of ℚ)) (t : Spec (.of B) ⟶ Spec (.of (wittRing p)))
    (L : Picard.Group ((Over.pullback t).obj (wittCurve p)).left) (h : L ∈ wittCondition p B t) :
    Picard.pull ((iterated p u).hom.left ≫ (iterated p t).inv.left) L ∈ degreeZeroClasses (fiber p ℚ) u := by
  let j := scalarMap ℤ (wittRing p)
  let e := fiberIso j (model p) (Over.mk t)
  have hg := degree_of_integer_condition p u (t ≫ j) (Picard.pull e.inv L) h
  have eq : integerFiberMap p (t ≫ j) ≫ e.inv = (iterated p t).inv.left :=
    (congrArg (· ≫ e.inv) (iterated_integer_map p t).symm).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) e.hom_inv_id).trans (Category.comp_id _)))
  have he := (Picard.pull_comp_apply ((iterated p u).hom.left ≫ integerFiberMap p (t ≫ j)) e.inv L).symm
  exact he.trans (congrArg (fun z ↦ Picard.pull z L) ((Category.assoc ..).trans ((iterated p u).hom.left ≫= eq))) ▸ hg
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
