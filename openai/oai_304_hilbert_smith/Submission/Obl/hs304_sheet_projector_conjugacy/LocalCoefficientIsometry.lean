import Submission.Obl.hs304_sheet_projector_conjugacy.LocalIsometry
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance coefficientLocalDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance coefficientLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance coefficientLocalRestrictionAdditive {X : TopCat.{0}} (V : Opens X) :
    (topologicalRestriction ℝ V).Additive := ⟨by intros; rfl⟩

/-- Agreement of the ordinary coefficient maps on an open set gives agreement
of their native lifts after the specified duality restriction. -/
theorem nativeRestriction_eq_of_coefficientRestriction {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} {A : LocalCategory (L X)} {F : RealSheaf X.top}
    (e : (localInclusion (L X)).obj A ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj F)
    (f g : A ⟶ A) (a b : F ⟶ F)
    (hf : (localInclusion (L X)).map f ≫ e.hom = e.hom ≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).map a)
    (hg : (localInclusion (L X)).map g ≫ e.hom = e.hom ≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).map b)
    (V : Opens X.top)
    (hab : (coefficientRestriction ℝ V).map a = (coefficientRestriction ℝ V).map b) :
    (M.restrict X (openSpace X V) (localOpenInclusion X V)
      (localOpenInclusion_open X V)).functor.map f =
    (M.restrict X (openSpace X V) (localOpenInclusion X V)
      (localOpenInclusion_open X V)).functor.map g := by
  let Y := openSpace X V
  let i := localOpenInclusion X V
  let hi := localOpenInclusion_open X V
  let I := localInclusion (L X)
  let J := localInclusion (L Y)
  let R := M.restrict X Y i hi
  let H := M.ambientRestriction X Y i hi
  let η := M.restrictionUnderlying X Y i hi
  let G := (topologicalRestriction ℝ V).rightDerivedFunctorPlus
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0
  let δ : H.functor ≅ G :=
    Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso i hi H
  let Q := topologicalRestriction ℝ V
  letI : Q.PreservesHomology :=
    openRestriction_exact ℝ (openInclusion V) (openInclusion_isOpenEmbedding V)
  have hsingle : G.map (S.map a) = G.map (S.map b) := by
    apply (cancel_mono (Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso Q 0 F).hom).mp
    rw [exactDerivedSingleIso_naturality Q 0 a,
      exactDerivedSingleIso_naturality Q 0 b, hab]
  have hG : G.map (I.map f) = G.map (I.map g) := by
    apply (cancel_mono (G.map e.hom)).mp
    have hf' := congrArg G.map hf
    have hg' := congrArg G.map hg
    simp only [Functor.map_comp] at hf' hg'
    exact hf'.trans ((congrArg (fun q => G.map e.hom ≫ q) hsingle).trans hg'.symm)
  have hH : H.functor.map (I.map f) = H.functor.map (I.map g) := by
    apply (cancel_mono (δ.hom.app (I.obj A))).mp
    rw [δ.hom.naturality, δ.hom.naturality, hG]
  apply J.map_injective
  apply (cancel_mono (η.hom.app A)).mp
  exact (η.hom.naturality f).trans
    ((congrArg (fun v => η.hom.app A ≫ v) hH).trans (η.hom.naturality g).symm)

/-- A locally constant family of coefficient maps preserves the native form
as soon as its constant members do. The coefficient comparison is fixed once,
so no comparison between iterated restrictions is required. -/
theorem locallyConstantCoefficient_preserves {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} (A : (M.duality X).Form) {F : RealSheaf X.top}
    (e : (localInclusion (L X)).obj A.obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj F)
    {K : Type} (m : LocallyConstant X.top K → (F ⟶ F))
    (v : LocallyConstant X.top K → (A.obj ≅ A.obj))
    (hv : ∀ u, (localInclusion (L X)).map (v u).hom ≫ e.hom = e.hom ≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).map (m u))
    (hm : ∀ (u : LocallyConstant X.top K) (z : K) (V : Opens X.top),
      (∀ x ∈ V, u x = z) →
      (coefficientRestriction ℝ V).map (m u) =
        (coefficientRestriction ℝ V).map (m (LocallyConstant.const X.top z)))
    (hconst : ∀ z : K,
      (v (LocallyConstant.const X.top z)).hom ≫ A.pairing.hom ≫
        (M.duality X).map (v (LocallyConstant.const X.top z)).hom = A.pairing.hom)
    (u : LocallyConstant X.top K) :
    (v u).hom ≫ A.pairing.hom ≫ (M.duality X).map (v u).hom = A.pairing.hom := by
  apply (localIsometryOfOpenIsometries M A e (v u) ?_).preserves
  intro x
  obtain ⟨V, hV, hx, hu⟩ := u.isLocallyConstant.exists_open x
  let O : Opens X.top := ⟨V, hV⟩
  refine ⟨O, hx, ?_⟩
  let Y := openSpace X O
  let R := M.restrict X Y (localOpenInclusion X O) (localOpenInclusion_open X O)
  have heq : R.functor.map (v u).hom =
      R.functor.map (v (LocallyConstant.const X.top (u x))).hom :=
    nativeRestriction_eq_of_coefficientRestriction M e _ _ _ _ (hv u)
      (hv (LocallyConstant.const X.top (u x))) O (hm u (u x) O hu)
  change R.functor.map (v u).hom ≫ (R.toDualityFunctor.mapForm A).pairing.hom ≫
    (M.duality Y).map (R.functor.map (v u).hom) =
      (R.toDualityFunctor.mapForm A).pairing.hom
  rw [heq]
  let c : A.Isometry A := ⟨v (LocallyConstant.const X.top (u x)), hconst (u x)⟩
  exact (Submission.Lib.HS304SemialgebraicWitt.nativeMapIsometry R.toDualityFunctor c).preserves

end
end Submission.Obl.hs304_sheet_projector_conjugacy
