-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/ConstantAcyclic/ResolutionAcyclic.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ConstantAcyclic/ResolutionAcyclic.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304ConstantSheafAcyclic/ResolutionAcyclic.lean.
-- Accepted o167 helpers are imported rather than copied.
-- Adapted from: here:o201, session x0734, commit f099211;
-- Submission/Obl/hs304_local_point_normalization/ResolutionAcyclic.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.ConvexAcyclic
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ResolutionZeros
import Submission.Obl.hs304_compact_source_bounded.LocalExactness
import Submission.Lib.HS304SheafWitt
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic

open Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

section Augmentation

variable {X : TopCat.{0}} {F : RealSheaf X} (R : InjectiveResolution F)

/-- The augmentation of an injective resolution extended to integer degrees. -/
def resolutionAugmentation : F ⟶ R.cochainComplex.X 0 :=
  R.ι.f 0 ≫ (R.cochainComplexXIso 0 0 rfl).inv

theorem resolutionAugmentation_comp_d :
    resolutionAugmentation R ≫ R.cochainComplex.d 0 1 = 0 := by
  rw [R.cochainComplex_d 0 1 0 1 rfl rfl]
  simp only [resolutionAugmentation, Category.assoc, Iso.inv_hom_id_assoc,
    R.ι_f_zero_comp_complex_d_assoc, zero_comp]

/-- The constant resolution's augmentation is the actual kernel in degree zero. -/
theorem resolutionAugmentation_exact :
    (ShortComplex.mk (resolutionAugmentation R) (R.cochainComplex.d 0 1)
      (resolutionAugmentation_comp_d R)).Exact := by
  let e : ShortComplex.mk (resolutionAugmentation R) (R.cochainComplex.d 0 1)
      (resolutionAugmentation_comp_d R) ≅
      ShortComplex.mk (R.ι.f 0) (R.cocomplex.d 0 1) R.ι_f_zero_comp_complex_d :=
    ShortComplex.isoMk (Iso.refl _) (R.cochainComplexXIso 0 0 rfl)
      (R.cochainComplexXIso 1 1 rfl)
      (by simp [resolutionAugmentation])
      (by
        change (R.cochainComplexXIso 0 0 rfl).hom ≫ R.cocomplex.d 0 1 =
          R.cochainComplex.d 0 1 ≫ (R.cochainComplexXIso 1 1 rfl).hom
        rw [R.cochainComplex_d 0 1 0 1 rfl rfl]
        simp)
  exact ShortComplex.exact_of_iso e.symm R.exact₀

theorem resolutionAugmentation_mono : Mono (resolutionAugmentation R) := by
  dsimp [resolutionAugmentation]
  infer_instance

/-- Degree-zero cocycles in an injective resolution lift sectionwise
through its augmentation. -/
theorem resolution_zeroCocycle_lift (W : Opens X)
    (s : (R.cochainComplex.X 0).obj.obj (op W))
    (hs : IsCocycle R.cochainComplex s) :
    ∃ f : F.obj.obj (op W), (resolutionAugmentation R).hom.app (op W) f = s :=
  moduleSheaf_sections_exact_of_left_exact (resolutionAugmentation_exact R)
    (resolutionAugmentation_mono R) W s (hs 1)

end Augmentation

section ConstantResolution

variable {X : TopCat.{0}} (R : InjectiveResolution (realConstant X))

/-- The canonical constant-sheaf resolution augmented by the concrete
locally constant model. -/
def constantResolutionAugmentation :
    locallyConstantModuleSheaf ℝ X ⟶ R.cochainComplex.X 0 :=
  (constantSheafLocallyConstantIso ℝ X).inv ≫ resolutionAugmentation R

theorem constantResolutionAugmentation_comp_d :
    constantResolutionAugmentation R ≫ R.cochainComplex.d 0 1 = 0 := by
  rw [constantResolutionAugmentation, Category.assoc, resolutionAugmentation_comp_d, comp_zero]

theorem constantResolution_zeroCocycle_lift (W : Opens X)
    (s : (R.cochainComplex.X 0).obj.obj (op W))
    (hs : IsCocycle R.cochainComplex s) :
    ∃ f : LocallyConstant W ℝ,
      (constantResolutionAugmentation R).hom.app (op W) f = s := by
  obtain ⟨f, hf⟩ := resolution_zeroCocycle_lift R W s hs
  let e := constantSheafLocallyConstantIso ℝ X
  refine ⟨e.hom.hom.app (op W) f, ?_⟩
  change (resolutionAugmentation R).hom.app (op W)
    (e.inv.hom.app (op W) (e.hom.hom.app (op W) f)) = s
  have he : e.inv.hom.app (op W) (e.hom.hom.app (op W) f) = f := by
    change ((e.hom ≫ e.inv).hom.app (op W)) f = f
    rw [e.hom_inv_id]
    rfl
  rw [he, hf]

/-- An actual injective resolution of the canonical real constant sheaf
has primitives in every positive degree near every compact convex set. -/
theorem constantResolution_coboundary_near_compact_convex
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : InjectiveResolution (realConstant (TopCat.of E)))
    {N : ℕ} (φ : E →ₗ[ℝ] (Fin N → ℝ)) (hφ : Continuous φ)
    (hinj : Function.Injective φ)
    (Z : Set E) (hZ : IsCompact Z) (hZc : Convex ℝ Z)
    (p q : ℤ) (hpq : p + 1 = q) (hq : 0 < q)
    (W : Opens E) (hZW : Z ⊆ W)
    (s : (R.cochainComplex.X q).obj.obj (op W)) (hs : IsCocycle R.cochainComplex s) :
    ∃ (W' : Opens E) (h : W' ≤ W), Z ⊆ (W' : Set E) ∧
      IsCoboundaryOn R.cochainComplex p s W' h := by
  haveI : FiniteDimensional ℝ E := FiniteDimensional.of_injective φ hinj
  apply Submission.Obl.hs304_closed_ball_constant_positive_acyclic.coboundary_near_compact_convex
    (φ : E → (Fin N → ℝ)) (φ.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isEmbedding
    (fun n => injective_moduleSheaf_isFlasque _) _
    (Submission.Obl.hs304_closed_ball_constant_positive_acyclic.resolution_zeroCocyclesNearConnected _ R)
    Z hZ (hZc.linear_image φ) p q hpq (by omega) W hZW s hs
  intro p q hpq hq U t ht z hz
  exact cochain_local_lifting_of_exactAt R.cochainComplex p q hpq
    (R.cochainComplex.exactAt_of_isLE 0 q (by omega)) U t (ht (q + 1)) z hz


end ConstantResolution

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic
