import Submission.Lib.HS304ProperSheaves.ExactDerivedHomologyNatIso
import Submission.Obl.hs304_compact_character_class_covariance.FunctorRoofs
import Mathlib.CategoryTheory.Linear.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304ProperSheaves

noncomputable section

/-- An exact real-linear functor preserves scalar action on each
cohomology object through the actual derived cohomology comparison. -/
theorem exactDerived_homology_map_scalar
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear ℝ C] [Linear ℝ D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.Linear ℝ]
    (A : DerivedCategory.Plus C) (q : ℤ) (u : End A) (c : ℝ)
    (hc : (DerivedCategory.Plus.homologyFunctor C q).map u =
      c • 𝟙 ((DerivedCategory.Plus.homologyFunctor C q).obj A)) :
    (DerivedCategory.Plus.homologyFunctor D q).map (F.rightDerivedFunctorPlus.map u) =
      c • 𝟙 ((DerivedCategory.Plus.homologyFunctor D q).obj
        (F.rightDerivedFunctorPlus.obj A)) := by
  let e := exactDerivedHomologyNatIso F q
  apply (cancel_mono (e.app A).hom).mp
  have hn := e.hom.naturality u
  change (DerivedCategory.Plus.homologyFunctor D q).map (F.rightDerivedFunctorPlus.map u) ≫
      e.hom.app A = e.hom.app A ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C q).map u) at hn
  change (DerivedCategory.Plus.homologyFunctor D q).map (F.rightDerivedFunctorPlus.map u) ≫
      e.hom.app A = (c • 𝟙 _) ≫ e.hom.app A
  rw [hn, hc, F.map_smul, F.map_id, Linear.comp_smul, Linear.smul_comp]
  change c • (e.hom.app A ≫ 𝟙 _) = c • (𝟙 _ ≫ e.hom.app A)
  exact congrArg (fun z => c • z)
    ((Category.comp_id (e.hom.app A)).trans (Category.id_comp (e.hom.app A)).symm)

/-- Scalar action of the ratio implies equality of the two actual
conjugations after any functor into a real-linear category. -/
theorem homology_conjugate_eq_of_scalar_ratio
    {C D : Type*} [Category* C] [Category* D] [Preadditive D] [Linear ℝ D]
    (H : C ⥤ D) {M N : C} (e d : M ≅ N) (u : End M) (c : ℝ)
    (hc : H.map (e.hom ≫ d.inv) = c • 𝟙 (H.obj M)) :
    H.map (e.inv ≫ u ≫ e.hom) = H.map (d.inv ≫ u ≫ d.hom) := by
  let e' := H.mapIso e
  let d' := H.mapIso d
  have hr : e'.hom ≫ d'.inv = c • 𝟙 (H.obj M) := by
    change H.map e.hom ≫ H.map d.inv = c • 𝟙 (H.obj M)
    simpa only [Functor.map_comp] using hc
  have hcomm : (e'.hom ≫ d'.inv) ≫ H.map u = H.map u ≫ (e'.hom ≫ d'.inv) := by
    rw [hr, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have h := iso_conjugate_eq_of_ratio_commutes e' d' (H.map u) hcomm
  change H.map e.inv ≫ H.map u ≫ H.map e.hom =
    H.map d.inv ≫ H.map u ≫ H.map d.hom at h
  simpa only [Functor.map_comp] using h

/-- Scalar action is invariant under an arbitrary change of object
identification. -/
theorem homology_map_scalar_of_conjugate
    {C D : Type*} [Category* C] [Category* D] [Preadditive D] [Linear ℝ D]
    (H : C ⥤ D) {M N : C} (e : M ≅ N) (u : End M) (c : ℝ)
    (hc : H.map (e.inv ≫ u ≫ e.hom) = c • 𝟙 (H.obj N)) :
    H.map u = c • 𝟙 (H.obj M) := by
  let e' := H.mapIso e
  have hu : e'.inv ≫ H.map u ≫ e'.hom = c • 𝟙 (H.obj N) := by
    change H.map e.inv ≫ H.map u ≫ H.map e.hom = c • 𝟙 (H.obj N)
    simpa only [Functor.map_comp] using hc
  apply (cancel_epi e'.inv).mp
  apply (cancel_mono e'.hom).mp
  simpa only [Category.assoc, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Iso.inv_hom_id] using hu

end
end Submission.Obl.hs304_compact_character_class_covariance
