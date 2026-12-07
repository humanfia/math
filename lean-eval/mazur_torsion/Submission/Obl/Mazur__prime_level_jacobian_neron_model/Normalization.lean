import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.ModelLifting
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NeronMapping
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NormalizationModel
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- A quasi-finite map which is an isomorphism over the generic open embeds
into a target relatively normal in that open. -/
theorem openImmersion_of_generic_iso {S T : Scheme.{u}} (i : T ⟶ S)
    [QuasiCompact i] [QuasiSeparated i] [IsSchemeTheoreticallyDominant i]
    {X Y : Over S} [Flat X.hom] [IsReduced X.left]
    [IsIso (pullback.fst Y.hom i).fromNormalization]
    (f : X ⟶ Y) [IsSeparated f.left] [QuasiCompact f.left]
    [LocallyOfFiniteType f.left] [LocallyQuasiFinite f.left] [IsIso ((Over.pullback i).map f)] :
    IsOpenImmersion f.left := by
  let j := pullback.fst Y.hom i
  let v := pullback.fst X.hom i
  let e := (Over.forget T).mapIso (asIso ((Over.pullback i).map f))
  have hw : e.hom ≫ j = v ≫ f.left := (base_change_square i f).w
  let a := e.inv ≫ v ≫ f.left.toNormalization
  have ha : a ≫ f.left.fromNormalization = j := by simp [a, ← hw]
  obtain ⟨s, hs, ht⟩ := lift_of_normalization_iso j a (𝟙 _) f.left.fromNormalization
    (by rw [ha, Category.comp_id])
  have hfac : f.left ≫ s = f.left.toNormalization := by
    apply ext_of_isDominant_of_isSeparated f.left.fromNormalization (by simp [ht]) v
    rw [← Category.assoc, ← hw, Category.assoc, hs]
    simp [a]
  have := isIso_fromNormalization_of_section f.left s hfac ht
  rw [← f.left.toNormalization_fromNormalization]
  infer_instance
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
