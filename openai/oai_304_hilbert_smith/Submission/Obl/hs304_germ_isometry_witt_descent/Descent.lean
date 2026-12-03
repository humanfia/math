import Submission.Lib.HS304RegularLocalWitt
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Obl.hs304_compact_support_image_duality.ExactFunctor
import Submission.Obl.hs304_proper_germ_quotient_identity.GermMaps

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_germ_isometry_witt_descent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u₁ u₂ u₃ v₁ v₂ v₃

section Pairings

variable {S : Type u₁} [Category.{v₁} S] [Preadditive S] [HasShift S ℤ]
  {L : Type u₂} [Category.{v₂} L] [Preadditive L] [HasShift L ℤ]
  {C : Type u₃} [Category.{v₃} C] [Preadditive C] [HasShift C ℤ]
  {DS : Duality S} {DL : Duality L} {DC : Duality C}

/-- Naturality of the duality comparison for a pulled-back pairing. -/
theorem map_pullback (R : DualityFunctor DS DL) (A : DS.Form)
    {Z : S} (s : Z ⟶ A.obj) :
    R.functor.map (s ≫ A.pairing.hom ≫ DS.map s) ≫ (R.compare Z).hom =
      R.functor.map s ≫ (R.mapForm A).pairing.hom ≫ DL.map (R.functor.map s) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [R.naturality s]
  simp [DualityFunctor.mapForm, Category.assoc]

/-- Two legs representing an isometry pull the global pairings back equally
on the germ. No form or lagrangian on their common source is needed. -/
theorem germ_pairings_eq (R : DualityFunctor DS DL) (A B : DS.Form)
    (e : (R.mapForm A).Isometry (R.mapForm B))
    {Z : S} (s : Z ⟶ A.obj) (t : Z ⟶ B.obj)
    (h : R.functor.map t = R.functor.map s ≫ e.iso.hom) :
    R.functor.map (s ≫ A.pairing.hom ≫ DS.map s) =
      R.functor.map (t ≫ B.pairing.hom ≫ DS.map t) := by
  apply (cancel_mono (R.compare Z).hom).mp
  rw [map_pullback, map_pullback, h, Duality.map_comp]
  simpa only [Category.assoc] using congrArg
    (fun z => R.functor.map s ≫ z ≫ DL.map (R.functor.map s)) e.preserves.symm

/-- Equal pulled-back pairings and two invertible quotient legs give an
actual isometry of the mapped global forms. -/
def roofIsometry (F : DualityFunctor DS DC) (A B : DS.Form)
    {Z : S} (s : Z ⟶ A.obj) (t : Z ⟶ B.obj)
    [IsIso (F.functor.map s)] [IsIso (F.functor.map t)]
    (h : F.functor.map (s ≫ A.pairing.hom ≫ DS.map s) =
      F.functor.map (t ≫ B.pairing.hom ≫ DS.map t)) :
    (F.mapForm A).Isometry (F.mapForm B) where
  iso := (asIso (F.functor.map s)).symm ≪≫ asIso (F.functor.map t)
  preserves := by
    have hp := congrArg (fun z => z ≫ (F.compare Z).hom) h
    rw [map_pullback, map_pullback] at hp
    have hc : DC.map (inv (F.functor.map s)) ≫ DC.map (F.functor.map s) = 𝟙 _ := by
      rw [← Duality.map_comp]
      simp
    apply (cancel_epi (F.functor.map s)).mp
    apply (cancel_mono (DC.map (F.functor.map s))).mp
    simpa [Duality.map_comp, Category.assoc, hc] using hp.symm

end Pairings

section Geometry

open Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_compact_support_image_duality (composeExact)
open Submission.Obl.hs304_proper_germ_quotient_identity.GermMaps

local instance descentDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance descentTestTri (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance descentLocalTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

set_option maxHeartbeats 1000000 in
/-- A germ isometry on any chart containing the closed complement descends
to an actual isometry after exact open-support localization. -/
theorem isometry_descent {j : ℕ} (T : Geometry j) (hG : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hcover : (Set.range i)ᶜ ⊆ Set.range k)
    {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasBinaryBiproducts C]
    (D : Duality C) (F : ExactDualityFunctor (T.duality X) D)
    (hF : F.functor.IsLocalization (openSupport X U i).trW)
    (A B : (T.duality X).Form)
    (e : (((T.inclusionDuality X).toDualityFunctor.comp
      (T.localTheory.restrict X N k hk).toDualityFunctor).mapForm A).Isometry
      (((T.inclusionDuality X).toDualityFunctor.comp
        (T.localTheory.restrict X N k hk).toDualityFunctor).mapForm B)) :
    Nonempty ((F.toDualityFunctor.mapForm A).Isometry (F.toDualityFunctor.mapForm B)) := by
  classical
  letI := hF
  let R := composeExact (T.inclusionDuality X) (T.localTheory.restrict X N k hk)
  change (R.toDualityFunctor.mapForm A).Isometry (R.toDualityFunctor.mapForm B) at e
  letI := F.additive
  obtain ⟨V, l, hl, hcoverV, Z, s, t, hs, hit, his, ht⟩ :=
    exists_iso_germ_roof T hG X U i hi N k hk hcover F.functor hF A.obj B.obj e.iso
  let H := T.localTheory.restrict N V l hl
  let G := composeExact R H
  let eV : (G.toDualityFunctor.mapForm A).Isometry (G.toDualityFunctor.mapForm B) := by
    refine ⟨H.functor.mapIso e.iso, ?_⟩
    have he := (nativeMapIsometry H.toDualityFunctor e).preserves
    simpa [G, composeExact, DualityFunctor.comp, DualityFunctor.mapForm,
      nativeMapIsometry, categoricalFunctor, categoricalForm,
      Submission.Lib.HS304CategoricalForms.DualityFunctor.mapIsometry,
      Functor.map_comp, Category.assoc] using he
  change G.functor.map t = G.functor.map s ≫ eV.iso.hom at ht
  letI : IsIso (F.functor.map s) :=
    Localization.inverts F.functor (openSupport X U i).trW s hs
  letI : IsIso (F.functor.map t) := hit
  have hpG := germ_pairings_eq G.toDualityFunctor A B eV s t ht
  have hpF : F.functor.map (s ≫ A.pairing.hom ≫ (T.duality X).map s) =
      F.functor.map (t ≫ B.pairing.hom ≫ (T.duality X).map t) := by
    exact map_eq_of_iterated_germ_eq T hG X U i hi N k hk V l hl hcoverV
      F.functor hF _ _ hpG
  exact ⟨roofIsometry F.toDualityFunctor A B s t hpF⟩

end Geometry

end
end Submission.Obl.hs304_germ_isometry_witt_descent
