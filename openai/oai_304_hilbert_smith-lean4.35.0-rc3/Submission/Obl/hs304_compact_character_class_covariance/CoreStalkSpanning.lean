import Submission.Obl.hs304_compact_character_class_covariance.NativeLocalClassRoofs
import Submission.Obl.hs304_compact_character_class_covariance.RealLocalStalkSpanning
import Submission.Obl.hs304_compact_character_class_covariance.PullbackStalks
import Submission.Obl.hs304_compact_character_class_covariance.FiberDenominators
import Submission.Obl.hs304_compact_source_germ_calculus.TestSpaces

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
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance coreStalkSpanningChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance coreStalkSpanningRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance coreStalkSpanningTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance coreStalkSpanningT2 (X : TestSpace) : T2Space X.top := supportTestT2 X

/-- The actual cohomology-stalk functor of proper direct image on the
fixed native core category. -/
def coreCohomologyStalkPush (X Y : TestSpace) (f : C(X.top, Y.top)) (y : Y.top) (q : ℤ) :
    TestCategory X.top ⥤ ModuleCat.{0} ℝ :=
  testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
    Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y

/-- Every vector in every pushed cohomology stalk is represented by core
arrows over a native constant single. The denominator is invertible on
that stalk, with the exact support hypothesis supplied by germ calculus. -/
theorem core_cohomology_stalk_spanning_roofs {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsClosedMap f) (y : Y.top) (q : ℤ) (B : TestCategory X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj
      (realConstant X.top)) :
    ∀ (A : TestCategory X.top) (x : (coreCohomologyStalkPush X Y f y q).obj A),
      ∃ (M : TestCategory X.top) (s : M ⟶ B) (t : M ⟶ A)
        (w : (coreCohomologyStalkPush X Y f y q).obj M),
        Function.Injective ((coreCohomologyStalkPush X Y f y q).map s).hom ∧
          ((coreCohomologyStalkPush X Y f y q).map t).hom w = x := by
  intro A x
  let f₀ := TopCat.ofHom f
  let P := derivedPushforward (R := ℝ) f₀
  obtain ⟨V, hy, g, v₀, hx⟩ := cohomology_stalk_local_real_single_spans
    Y.top (P.obj A.obj) q y x
  let O : Opens X.top := (Opens.map f₀).obj ⟨{y}ᶜ, isOpen_compl_singleton⟩
  let U := openTestSpace X O
  let i := openTestInclusion X O
  let N := openTestSpace X ((Opens.map f₀).obj V)
  let k := openTestInclusion X ((Opens.map f₀).obj V)
  let f' := restrictedProjection f₀ V
  let y₀ : V := ⟨y, hy⟩
  have hrange : Set.range i = O := range_openTestInclusion X O
  have hZ : (Set.range i)ᶜ ⊆ Set.range k := by
    intro z hz
    rw [hrange] at hz
    change ¬ f z ≠ y at hz
    have he : f z = y := Classical.not_not.mp hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    change f z ∈ V
    simpa only [he] using hy
  have hsourceFiber : f' ⁻¹' {y₀} ⊆ k ⁻¹' (Set.range i)ᶜ := by
    intro z hz
    change k z ∉ Set.range i
    rw [hrange]
    change ¬ f (k z) ≠ y
    intro hne
    exact hne (congrArg Subtype.val hz)
  obtain ⟨W, hyW, M, s, t, hs, w, hw⟩ := local_target_class_has_native_roof
    T hT X U N i (openTestInclusion_isOpenEmbedding X O) f₀ f' k
    (openTestInclusion_isOpenEmbedding X ((Opens.map f₀).obj V))
    (openInclusion V) (openInclusion_isOpenEmbedding V) (preimageOpen_isPullback f₀ V)
    hZ (restrictedProjection_isClosedMap f₀ V hf) y₀ hsourceFiber q B eB A g
  let V₀ := derivedPullback (R := ℝ) (openInclusion V)
  let R := derivedPullback (R := ℝ) (openInclusion W)
  let y₁ : W := ⟨y₀, hyW⟩
  let H₀ := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
    Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
  let H₁ := DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of W)) q ⋙
    Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y₁
  let e := actualOpenCohomologyStalkIso Y.top V y₀ q
  let d := derivedPullbackCohomologyStalkIso (openInclusion W) y₁ q
  let E : (V₀ ⋙ R) ⋙ H₁ ≅ H₀ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft V₀ d ≪≫ e
  let C := (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of V)) q).obj
    (realConstant (TopCat.of V))
  let u := d.inv.app C v₀
  let vM := E.hom.app (P.obj M.obj) (H₁.map w u)
  have hdenom : IsIso ((coreCohomologyStalkPush X Y f y q).map s) :=
    cohomologyStalkPush_inverts_openSupport X U Y i f y
      (fun z => z.property) q s hs
  letI := hdenom
  refine ⟨M, s, t, vM, (ModuleCat.mono_iff_injective _).mp (by infer_instance), ?_⟩
  have hmap := natIso_lifted_vector (V₀ ⋙ R) H₁ H₀ E (P.map t.hom)
    w (R.map g) hw u
  change ((coreCohomologyStalkPush X Y f y q).map t).hom vM =
    E.hom.app (P.obj A.obj) (H₁.map (R.map g) u) at hmap
  apply hmap.trans
  change e.hom.app (P.obj A.obj)
    (d.hom.app (V₀.obj (P.obj A.obj))
      (H₁.map (R.map g) (d.inv.app C v₀))) = x
  have hd := natIso_map_on_inverse_vector d g v₀
  exact (congrArg (fun z => e.hom.app (P.obj A.obj) z) hd).trans hx

end
end Submission.Obl.hs304_compact_character_class_covariance
