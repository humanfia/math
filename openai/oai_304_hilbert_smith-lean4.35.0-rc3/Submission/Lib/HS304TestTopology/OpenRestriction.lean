-- Adapted from: here:o028
import Submission.Lib.HS304CoefficientSheaf

/-!
# Restriction of the actual direct-image coefficient sheaf

Over an open base region, the direct image of locally constant coefficients
is the direct image of the restricted coefficient sheaf along the restricted
projection. The comparison is an actual sheaf isomorphism, obtained from the
explicit homeomorphism between the two section domains.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace Topology Opposite Set
open Submission.Lib.HS304CoefficientSheaf

abbrev openInclusion {Y : TopCat.{0}} (U : Opens Y) : TopCat.of U ⟶ Y :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem openInclusion_isOpenEmbedding {Y : TopCat.{0}} (U : Opens Y) :
    IsOpenEmbedding (openInclusion U) := U.isOpen.isOpenEmbedding_subtypeVal

/-- The actual open restriction functor in its sectionwise model. -/
noncomputable def coefficientRestriction (R : Type) [Ring R] {Y : TopCat.{0}} (U : Opens Y) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) ⥤
      CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} R) :=
  (openInclusion_isOpenEmbedding U).sheafPullback (ModuleCat.{0} R)

/-- The sectionwise open restriction preserves limits, in particular the
actual kernels used to define character sheaves. -/
theorem coefficientRestriction_preservesLimits (R : Type) [Ring R]
    {Y : TopCat.{0}} (U : Opens Y) :
    CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} (coefficientRestriction R U) := by
  letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0}
      (coefficientRestriction R U ⋙ sheafToPresheaf
        (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} R)) := by
    change CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0}
      (sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) ⋙
        (Functor.whiskeringLeft (Opens (TopCat.of U))ᵒᵖ (Opens Y)ᵒᵖ (ModuleCat.{0} R)).obj
          (openInclusion_isOpenEmbedding U).functor.op)
    infer_instance
  exact CategoryTheory.Limits.preservesLimits_of_reflects_of_preserves
    (coefficientRestriction R U)
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} R))

theorem coefficientRestriction_preservesZeroMorphisms (R : Type) [Ring R]
    {Y : TopCat.{0}} (U : Opens Y) :
    (coefficientRestriction R U).PreservesZeroMorphisms :=
  ⟨by intro F G; rfl⟩

/-- Restrict a projection to the preimage of the base region. -/
def restrictedProjection {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    TopCat.of (q ⁻¹' (U : Set Y)) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨q x.1, x.2⟩, by fun_prop⟩

/-- The two ordinary section domains in the open-restriction comparison. -/
noncomputable def sectionRestrictionHomeomorph {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (O : Opens U) :
    {x : q ⁻¹' (U : Set Y) | restrictedProjection q U x ∈ O} ≃ₜ
      {x : X | q x ∈ (Subtype.val : U → Y) '' (O : Set U)} where
  toFun x := ⟨x.1.1, ⟨⟨q x.1.1, x.1.2⟩, x.2, rfl⟩⟩
  invFun x :=
    let hx : q x.1 ∈ U := by
      obtain ⟨y, hy, he⟩ := x.2
      exact he ▸ y.2
    ⟨⟨x.1, hx⟩, by
      change (⟨q x.1, hx⟩ : U) ∈ O
      obtain ⟨y, hy, he⟩ := x.2
      exact (show y = (⟨q x.1, hx⟩ : U) from Subtype.ext he) ▸ hy⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := Subtype.ext rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- Pulling sections along a homeomorphism is an actual coefficient-module
isomorphism. -/
noncomputable def locallyConstantComapLinearEquiv (R A : Type) [Ring R]
    [AddCommGroup A] [Module R A] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : LocallyConstant Y A ≃ₗ[R] LocallyConstant X A where
  toFun f := f.comap ⟨e, e.continuous⟩
  invFun f := f.comap ⟨e.symm, e.symm.continuous⟩
  left_inv f := by ext x; change f (e (e.symm x)) = f x; rw [e.apply_symm_apply]
  right_inv f := by ext x; change f (e.symm (e x)) = f x; rw [e.symm_apply_apply]
  map_add' f g := by ext x; rfl
  map_smul' r f := by ext x; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Open restriction commutes with the actual direct image of locally
constant coefficients. -/
noncomputable def locallyConstantPushforwardRestrictionIso (R A : Type) [Ring R]
    [AddCommGroup A] [Module R A] {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (coefficientRestriction R U).obj (locallyConstantPushforward R A q) ≅
      locallyConstantPushforward R A (restrictedProjection q U) := by
  let F := (coefficientRestriction R U).obj (locallyConstantPushforward R A q)
  let G := locallyConstantPushforward R A (restrictedProjection q U)
  let eta : F.obj ≅ G.obj := NatIso.ofComponents
    (fun O => (locallyConstantComapLinearEquiv R A
      (sectionRestrictionHomeomorph q U O.unop)).toModuleIso)
    (by intro O P i; ext s x; rfl)
  exact (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of U))
    (ModuleCat.{0} R)).preimageIso eta

/-- An upstairs map over the base restricts to the preimage of an open
base set. -/
def restrictedUpstairsMap {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) :
    C(q ⁻¹' (U : Set Y), q ⁻¹' (U : Set Y)) :=
  ⟨fun x => ⟨h x.1, by change q (h x.1) ∈ U; rw [hq]; exact x.2⟩, by fun_prop⟩

theorem restrictedProjection_upstairsMap {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x)
    (x : q ⁻¹' (U : Set Y)) :
    restrictedProjection q U (restrictedUpstairsMap q U h hq x) =
      restrictedProjection q U x := Subtype.ext (hq x.1)

set_option backward.isDefEq.respectTransparency false in
/-- The open restriction comparison intertwines the actual character
operators, including their full complex scalar term. -/
theorem characterSheafOperator_restriction {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) :
    (coefficientRestriction ℝ U).map (characterSheafOperator q h hq zeta) ≫
        (locallyConstantPushforwardRestrictionIso ℝ ℂ q U).hom =
      (locallyConstantPushforwardRestrictionIso ℝ ℂ q U).hom ≫
        characterSheafOperator (restrictedProjection q U) (restrictedUpstairsMap q U h hq)
          (restrictedProjection_upstairsMap q U h hq) zeta := by
  apply (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of U)).map_injective
  ext O s x
  rfl

/-- Restriction of the original character kernel is the actual character
kernel of the projection over that open region. -/
noncomputable def characterEigenSheafRestrictionIso {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) :
    (coefficientRestriction ℝ U).obj (characterEigenSheaf q h hq zeta) ≅
      characterEigenSheaf (restrictedProjection q U) (restrictedUpstairsMap q U h hq)
        (restrictedProjection_upstairsMap q U h hq) zeta := by
  letI := coefficientRestriction_preservesLimits ℝ U
  letI := coefficientRestriction_preservesZeroMorphisms ℝ U
  exact CategoryTheory.Limits.PreservesKernel.iso (coefficientRestriction ℝ U)
      (characterSheafOperator q h hq zeta) ≪≫
    CategoryTheory.Limits.kernel.mapIso
      ((coefficientRestriction ℝ U).map (characterSheafOperator q h hq zeta))
      (characterSheafOperator (restrictedProjection q U) (restrictedUpstairsMap q U h hq)
        (restrictedProjection_upstairsMap q U h hq) zeta)
      (locallyConstantPushforwardRestrictionIso ℝ ℂ q U)
      (locallyConstantPushforwardRestrictionIso ℝ ℂ q U)
      (characterSheafOperator_restriction q U h hq zeta)

end Submission.Lib.HS304TestTopology
