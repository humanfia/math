-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/InjectiveExtLinear.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/InjectiveExtLinear.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304SupportedCostalk/InjectiveExtLinear.lean. Mathlib-only; no point normalization is used.
-- Adapted from: here:o201, session x0734, commit 2e2426e;
-- Submission/Obl/hs304_local_point_normalization/InjectiveExtLinear.lean.
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.Yoneda

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.InjectiveHomology

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
  [HasExt C] {A B : C} (I : InjectiveResolution B)

/-- Scalar multiplication of cocycle representatives agrees with scalar
multiplication in the actual Ext group. -/
theorem extMk_smul {n : ℕ} (f : A ⟶ I.cocomplex.X n) (m : ℕ) (hm : n + 1 = m)
    (hf : f ≫ I.cocomplex.d n m = 0) (r : R) :
    I.extMk (r • f) m hm (by rw [Linear.smul_comp, hf, smul_zero]) =
      r • I.extMk f m hm hf := by
  let φ : InjectiveResolution.Hom I I (r • 𝟙 B) :=
    { hom := r • 𝟙 I.cocomplex
      ι_f_zero_comp_hom_f_zero := by
        simp only [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
          CochainComplex.single₀_map_f_zero]
        change I.ι.f 0 ≫ (r • 𝟙 (I.cocomplex.X 0)) = (r • 𝟙 B) ≫ I.ι.f 0
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] }
  rw [Abelian.Ext.smul_eq_comp_mk₀, InjectiveResolution.extMk_comp_mk₀ _ _ _ _ φ]
  congr 1
  simp only [φ, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    Linear.comp_smul, Category.comp_id]

/-- Positive-degree Ext is the actual homology module of the ordinary
linear Hom complex of a chosen injective resolution. -/
def extLinearEquivHomology (p : ℕ) :
    Abelian.Ext A B (p + 1) ≃ₗ[R]
      (((linearCoyoneda R C).obj (op A)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex |>.homology (p + 1) := by
  let F := (linearCoyoneda R C).obj (op A)
  let L := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let S := L.sc' p (p + 1) (p + 2)
  let e : S.g.hom.ker →ₗ[R] Abelian.Ext A B (p + 1) :=
    { toFun := fun f => I.extMk f.val (p + 2) rfl f.property
      map_add' := by
        intro f g
        exact (I.add_extMk f.val g.val (p + 2) rfl f.property g.property).symm
      map_smul' := by
        intro r f
        exact extMk_smul I f.val (p + 2) rfl f.property r }
  have he_surj : Function.Surjective e := by
    intro α
    obtain ⟨f, hf, hα⟩ := I.extMk_surjective α (p + 2) rfl
    exact ⟨⟨f, hf⟩, hα⟩
  have he_ker : LinearMap.ker e = LinearMap.range S.moduleCatToCycles := by
    ext f
    change I.extMk f.val (p + 2) rfl f.property = 0 ↔
      ∃ g, S.moduleCatToCycles g = f
    rw [I.extMk_eq_zero_iff f.val (p + 2) rfl f.property p rfl]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  let q : S.moduleCatLeftHomologyData.H ≃ₗ[R] Abelian.Ext A B (p + 1) :=
    (Submodule.quotEquivOfEq _ _ he_ker.symm).trans (e.quotKerEquivOfSurjective he_surj)
  exact ((L.homologyIsoSc' p (p + 1) (p + 2) (by simp) (by simp)).toLinearEquiv.trans
    (S.moduleCatHomologyIso.toLinearEquiv.trans q)).symm

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.InjectiveHomology
