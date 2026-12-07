import Submission.Obl.hs304_compact_character_class_covariance.SphereOpenScalar
import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance nativeSphereScalarChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance nativeSphereScalarTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeSphereScalarLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Every natural endomorphism of the given native push from the sphere
is scalar on actual cohomology after the given native open restriction. -/
theorem nativeSpherePush_germ_homology_scalar {j : ℕ} (T : Geometry j)
    (Y : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (N : TestSpace) (k : C(N.top, Y.top)) (hk : IsOpenEmbedding k)
    (θ : (T.push (TestSpace.sphere (2 * j + 3)) Y f).functor ⟶
      (T.push (TestSpace.sphere (2 * j + 3)) Y f).functor) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q).map
        ((localInclusion (T.localData N)).map
          ((germFunctor T Y N k hk).map (θ.app A))) =
      c • 𝟙 ((DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q).obj
        ((localInclusion (T.localData N)).obj
          ((germFunctor T Y N k hk).obj
            ((T.push (TestSpace.sphere (2 * j + 3)) Y f).functor.obj A)))) := by
  let F := (T.push (TestSpace.sphere (2 * j + 3)) Y f).functor
  let α := T.underlyingPush (TestSpace.sphere (2 * j + 3)) Y f
  let τ := α.inv ≫ Functor.whiskerRight θ (testInclusion Y.top) ≫ α.hom
  obtain ⟨c, hc⟩ := spherePush_open_naturalEnd_homology_scalar T Y f N.top
    (TopCat.ofHom k) hk τ q
  refine ⟨c, ?_⟩
  intro A
  let R := derivedRestriction (TopCat.ofHom k) hk
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q
  let η := germFunctorIso T Y N k hk
  let e := η.app (F.obj A) ≪≫ R.mapIso (α.app A)
  let u := (localInclusion (T.localData N)).map ((germFunctor T Y N k hk).map (θ.app A))
  have he : e.inv ≫ u ≫ e.hom = R.map (τ.app A) := by
    dsimp only [e, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom, u]
    simp only [Category.assoc]
    change R.map (α.inv.app A) ≫ η.inv.app (F.obj A) ≫
      (localInclusion (T.localData N)).map ((germFunctor T Y N k hk).map (θ.app A)) ≫
      η.hom.app (F.obj A) ≫ R.map (α.hom.app A) = R.map (τ.app A)
    rw [germFunctor_map_eq]
    simp only [η, F, Category.assoc, Iso.inv_hom_id_app_assoc]
    change R.map (α.inv.app A) ≫ R.map (θ.app A).hom ≫ R.map (α.hom.app A) =
      R.map (α.inv.app A ≫ (testInclusion Y.top).map (θ.app A) ≫ α.hom.app A)
    rw [R.map_comp, R.map_comp]
    rfl
  have hh := (congrArg H.map he).trans (hc A)
  exact homology_map_scalar_of_conjugate H e u c hh

/-- In particular, arbitrary local native endomorphisms commute on
cohomology with the restricted global native comparison defect. -/
theorem nativeSpherePush_germ_homology_commutes {j : ℕ} (T : Geometry j)
    (Y : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (N : TestSpace) (k : C(N.top, Y.top)) (hk : IsOpenEmbedding k)
    (θ : (T.push (TestSpace.sphere (2 * j + 3)) Y f).functor ⟶
      (T.push (TestSpace.sphere (2 * j + 3)) Y f).functor)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (u : End ((germFunctor T Y N k hk).obj
      ((T.push (TestSpace.sphere (2 * j + 3)) Y f).functor.obj A))) (q : ℤ) :
    (localInclusion (T.localData N) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q).map
        ((germFunctor T Y N k hk).map (θ.app A) ≫ u) =
      (localInclusion (T.localData N) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q).map
        (u ≫ (germFunctor T Y N k hk).map (θ.app A)) := by
  obtain ⟨c, hc⟩ := nativeSpherePush_germ_homology_scalar T Y f N k hk θ q
  let H := localInclusion (T.localData N) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q
  have hc' : H.map ((germFunctor T Y N k hk).map (θ.app A)) = c • 𝟙 _ := hc A
  change H.map ((germFunctor T Y N k hk).map (θ.app A) ≫ u) =
    H.map (u ≫ (germFunctor T Y N k hk).map (θ.app A))
  rw [H.map_comp, H.map_comp, hc', Linear.smul_comp, Linear.comp_smul]
  erw [Category.id_comp]

/-- Conjugating a punctured native endomorphism by any global native
sphere-push comparison defect leaves all actual cohomology maps unchanged. -/
theorem nativeSpherePush_germ_homology_conjugation_eq {j : ℕ} (T : Geometry j)
    (Y : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (N : TestSpace) (k : C(N.top, Y.top)) (hk : IsOpenEmbedding k)
    (θ : (T.push (TestSpace.sphere (2 * j + 3)) Y f).functor ≅
      (T.push (TestSpace.sphere (2 * j + 3)) Y f).functor)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (u : End ((germFunctor T Y N k hk).obj
      ((T.push (TestSpace.sphere (2 * j + 3)) Y f).functor.obj A))) (q : ℤ) :
    (localInclusion (T.localData N) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q).map
        ((germFunctor T Y N k hk).map (θ.inv.app A) ≫ u ≫
          (germFunctor T Y N k hk).map (θ.hom.app A)) =
      (localInclusion (T.localData N) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q).map u := by
  let S := germFunctor T Y N k hk
  let H := localInclusion (T.localData N) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q
  let d := H.mapIso (S.mapIso (θ.app A))
  have hc := nativeSpherePush_germ_homology_commutes T Y f N k hk θ.hom A u q
  change H.map (S.map (θ.hom.app A) ≫ u) = H.map (u ≫ S.map (θ.hom.app A)) at hc
  rw [H.map_comp, H.map_comp] at hc
  change d.hom ≫ H.map u = H.map u ≫ d.hom at hc
  change H.map (S.map (θ.inv.app A) ≫ u ≫ S.map (θ.hom.app A)) = H.map u
  rw [H.map_comp, H.map_comp]
  change d.inv ≫ H.map u ≫ d.hom = H.map u
  rw [← hc, Iso.inv_hom_id_assoc]

end
end Submission.Obl.hs304_compact_character_class_covariance
