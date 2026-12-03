import Submission.Obl.hs304_compact_character_class_covariance.OpenDerivedClasses
import Submission.Obl.hs304_compact_character_class_covariance.PullbackGermRoofs
import Submission.Obl.hs304_compact_character_class_covariance.SourceRoofNeighborhood

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304ProperSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativeClassRoofChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance nativeClassRoofRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance nativeClassRoofTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- A local target class lifts, after a further target shrinking, through
actual native core arrows with the precise open-support denominator.
The source fiber only needs to lie in the closed complement of that open. -/
theorem local_target_class_has_native_roof {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X U N : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    {Y V : TopCat.{0}} (f : X.top ⟶ Y) (f' : N.top ⟶ V)
    (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (v : V ⟶ Y) (hv : IsOpenEmbedding v)
    (sq : IsPullback (TopCat.ofHom k) f' f v)
    (hZ : (Set.range i)ᶜ ⊆ Set.range k)
    (hf' : IsClosedMap f') (y : V)
    (hfiber : f' ⁻¹' {y} ⊆ k ⁻¹' (Set.range i)ᶜ)
    (n : ℤ) (B : TestCategory X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) n).obj
      (realConstant X.top)) (A : TestCategory X.top)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf V) n).obj (realConstant V) ⟶
      (derivedPullback (R := ℝ) v).obj ((derivedPushforward (R := ℝ) f).obj A.obj)) :
    ∃ (W : Opens V) (_hy : y ∈ W) (M : TestCategory X.top)
      (s : M ⟶ B) (t : M ⟶ A), (openSupport X U i).trW s ∧
      ∃ w : (derivedPullback (R := ℝ) (openInclusion W)).obj
          ((DerivedCategory.Plus.singleFunctor (RealSheaf V) n).obj (realConstant V)) ⟶
        (derivedPullback (R := ℝ) (openInclusion W)).obj
          ((derivedPullback (R := ℝ) v).obj ((derivedPushforward (R := ℝ) f).obj M.obj)),
        w ≫ (derivedPullback (R := ℝ) (openInclusion W)).map
            ((derivedPullback (R := ℝ) v).map ((derivedPushforward (R := ℝ) f).map t.hom)) =
          (derivedPullback (R := ℝ) (openInclusion W)).map g := by
  let K := derivedPullback (R := ℝ) (TopCat.ofHom k)
  let b : K.obj B.obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf N.top) n).obj (realConstant N.top) :=
    K.mapIso eB ≪≫ derivedConstantPullbackIso (TopCat.ofHom k) n
  let e := canonicalOpenBaseChangeIso ℝ f f' (TopCat.ofHom k) v hk hv sq
  let g' := g ≫ e.hom.app A.obj
  let a := b.hom ≫ constantDerivedClassEquiv f' n (K.obj A.obj) g'
  let p := (derivedConstantPullbackIso f' n).hom ≫ b.inv
  have hgp : ((derivedPullbackPushforwardAdjunction (R := ℝ) f').homEquiv _ _).symm g' =
      p ≫ a := by
    dsimp only [p, a]
    rw [constantDerivedClassEquiv_apply]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rfl
  obtain ⟨N', l, hl, hN', M, s, t, hs, hiso, ht⟩ :=
    pullback_germ_roof T hT X U i hi N k hk hZ B A a
  have hwhole : f' ⁻¹' {y} ⊆ Set.range (TopCat.ofHom l) := by
    intro z hz
    obtain ⟨w, hw⟩ := hN' (hfiber hz)
    exact ⟨w, hk.injective hw⟩
  obtain ⟨W, hy, w, hw⟩ := derivedClass_lift_near_fiber_of_source_roof
    f' hf' y (TopCat.ofHom l) hl hwhole _ g' p a hgp
    (K.map s.hom) (K.map t.hom) hiso ht
  let R := derivedPullback (R := ℝ) (openInclusion W)
  let E := Functor.isoWhiskerRight e R
  have hw' : w ≫ ((K ⋙ derivedPushforward (R := ℝ) f') ⋙ R).map t.hom =
      R.map g ≫ E.hom.app A.obj := by
    change w ≫ R.map ((derivedPushforward (R := ℝ) f').map (K.map t.hom)) =
      R.map g ≫ R.map (e.hom.app A.obj)
    change w ≫ R.map ((derivedPushforward (R := ℝ) f').map (K.map t.hom)) =
      R.map (g ≫ e.hom.app A.obj) at hw
    rw [R.map_comp] at hw
    exact hw
  obtain ⟨w', hw'⟩ := targetClass_lift_of_natIso E (R.map g) t.hom w hw'
  exact ⟨W, hy, M, s, t, hs, w', hw'⟩

end
end Submission.Obl.hs304_compact_character_class_covariance
