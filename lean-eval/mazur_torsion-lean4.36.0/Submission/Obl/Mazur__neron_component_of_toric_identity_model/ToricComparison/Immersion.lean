import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NormalizationModel
import Submission.Lib.AbelianHomExtension
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
namespace Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.GroupHomExtension Submission.Lib.AbelianHomExtension
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {X Y : Over (Spec (.of R))}
/-- The relative normalization of a smooth target in a flat smooth source with
the same generic fiber is the target itself. -/
theorem normalization_comparison (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom]
    [QuasiCompact f.left] [QuasiSeparated f.left]
    (hg : IsIso ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map f).left) :
    IsIso f.left.fromNormalization := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let j := pullback.fst X.hom i
  let k := pullback.fst Y.hom i
  let q := ((Over.pullback i).map f).left
  have : IsIso q := hg
  have hq : q ≫ k = j ≫ f.left := pullback.lift_fst ..
  let a := inv q ≫ j ≫ f.left.toNormalization
  have ha : a ≫ f.left.fromNormalization = k := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, f.left.toNormalization_fromNormalization, ← hq,
      IsIso.inv_hom_id_assoc]
  have : IsIso i.fromNormalization := isIso_generic_fromNormalization R K
  obtain ⟨s,hs,ht⟩ := extend_section_integral_of_smooth i Y.hom f.left.fromNormalization a ha
  apply isIso_fromNormalization_of_section f.left s _ ht
  have := reduced_smooth_over_domain R X.hom
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsDominant j := inferInstanceAs (IsDominant (pullback.fst X.hom i))
  apply ext_of_isDominant_of_isSeparated f.left.fromNormalization _ j
  · rw [← Category.assoc, ← hq, Category.assoc, hs]
    simp only [a, IsIso.hom_inv_id_assoc]
  · simp only [Category.assoc,ht,Category.comp_id,f.left.toNormalization_fromNormalization]
/-- A quasi-finite comparison between smooth models with isomorphic generic
fibers is an open immersion when the source is separated and quasi-compact. -/
theorem openImmersion_of_generic_iso (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom] [LocallyQuasiFinite f.left]
    (hg : IsIso ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map f).left) :
    IsOpenImmersion f.left := by
  have : Smooth (f.left ≫ Y.hom) := f.w ▸ ‹Smooth X.hom›
  have : IsSeparated (f.left ≫ Y.hom) := f.w ▸ ‹IsSeparated X.hom›
  have : QuasiCompact (f.left ≫ Y.hom) := f.w ▸ ‹QuasiCompact X.hom›
  have := locallyOfFiniteType_of_comp f.left Y.hom
  have := IsSeparated.of_comp f.left Y.hom
  have := QuasiCompact.of_comp f.left Y.hom
  have := normalization_comparison K f hg
  nth_rw 1 [← f.left.toNormalization_fromNormalization]
  infer_instance
end
end Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
