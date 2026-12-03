import Submission.Obl.hs304_sheet_projector_conjugacy.AmbientMultiplier
import Submission.Obl.hs304_sheet_projector_conjugacy.ExactSingleNaturality
import Submission.Obl.hs304_sheet_projector_conjugacy.NativeTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance (Z : TopCat.{0}) : (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated
local instance {Z : TopCat.{0}} (U : Opens Z) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩

private theorem composeIntertwiners {D : Type*} [Category* D] {A B C D' : D}
    (a : A ⟶ A) (b : B ⟶ B) (c : C ⟶ C) (d : D' ⟶ D')
    (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D')
    (hu : a ≫ u = u ≫ b) (hv : b ≫ v = v ≫ c) (hw : c ≫ w = w ≫ d) :
    a ≫ (u ≫ v ≫ w) = (u ≫ v ≫ w) ≫ d := by
  rw [← Category.assoc a u, hu]
  simp only [Category.assoc]
  rw [← Category.assoc b v, hv]
  simp only [Category.assoc]
  rw [hw]

/-- The literal open model is natural for every endomorphism of the
original orbit sheaf, including every pinned subset projector. -/
theorem orbitOpenModelIso_naturality {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    (f : C.orbitCoefficient ⟶ C.orbitCoefficient) :
    (restriction T X (t C.infinity)).map
        ((derivedPush (TopCat.ofHom t)).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map f)) ≫
        (orbitOpenModelIso T C X t).hom =
      (orbitOpenModelIso T C X t).hom ≫
        (derivedPush (restrictedProjection (TopCat.ofHom t)
          (puncturedOpen X (t C.infinity)))).map
          ((DerivedCategory.Plus.singleFunctor
            (RealSheaf (TopCat.of (orbitTestOpen C X t))) 0).map
            ((coefficientRestriction ℝ (orbitTestOpen C X t)).map f)) := by
  let U := orbitTestOpen C X t
  let O := puncturedOpen X (t C.infinity)
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0
  let S' := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
  let F := derivedPush (TopCat.ofHom t)
  let G := derivedPush (restrictedProjection (TopCat.ofHom t) O)
  let R := coefficientRestriction ℝ U
  letI : R.Additive := ⟨by intros; rfl⟩
  letI : R.PreservesHomology := openRestriction_exact ℝ
    (openInclusion U) (openInclusion_isOpenEmbedding U)
  let a := S.obj C.orbitCoefficient
  let e₁ := (puncturedRestrictionIso T X (t C.infinity)).app (F.obj a)
  let θ := derivedPushforwardOpenRestrictionIso ℝ (TopCat.ofHom t) O
  let e₂ := θ.app a
  let e₃ := exactDerivedSingleIso
    (C := RealSheaf (TopCat.of C.Orbit)) (D := RealSheaf (TopCat.of U)) R 0 C.orbitCoefficient
  have h₁ := (puncturedRestrictionIso T X (t C.infinity)).hom.naturality (F.map (S.map f))
  have h₂ := θ.hom.naturality (S.map f)
  have h₃ := congrArg G.map
    (exactDerivedSingleIso_naturality
      (C := RealSheaf (TopCat.of C.Orbit)) (D := RealSheaf (TopCat.of U)) R 0 f)
  simp only [Functor.map_comp] at h₃
  exact composeIntertwiners _ _ _ _ e₁.hom e₂.hom (G.map e₃.hom) h₁ h₂ h₃

private theorem transferIntertwiner {A : Type*} [Category* A] {X Y : A}
    (e : X ≅ Y) (P Q : X ⟶ X) (P' Q' v : Y ⟶ Y)
    (hP : P ≫ e.hom = e.hom ≫ P') (hQ : Q ≫ e.hom = e.hom ≫ Q')
    (hv : P' ≫ v = v ≫ Q') :
    P ≫ (e.hom ≫ v ≫ e.inv) = (e.hom ≫ v ≫ e.inv) ≫ Q := by
  have hi : e.inv ≫ Q = Q' ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, hQ, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc P e.hom, hP]
  simp only [Category.assoc]
  rw [hi, ← Category.assoc P' v, hv, Category.assoc]

/-- The literal ambient automorphism conjugates every pinned orbit
projector after the actual test pushforward and punctured restriction. -/
theorem ambientSheetIso_projector {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top)) {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)) :
    ambientOrbitProjector T C X t ((fun z => χ a * z) '' E) ≫
        (ambientSheetIso T C X t ht hinfty β hβ χ a).hom =
      (ambientSheetIso T C X t ht hinfty β hβ χ a).hom ≫
        ambientOrbitProjector T C X t E := by
  let U := orbitTestOpen C X t
  let R := coefficientRestriction ℝ U
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0 ⋙
    derivedPush (restrictedProjection (TopCat.ofHom t) (puncturedOpen X (t C.infinity)))
  let e := orbitOpenModelIso T C X t
  let m := sheetRealIso C U (orbitTestOpen_subset C X t V ht) hinfty β hβ χ a
  have hm : F.map (R.map (C.orbitProjector ((fun z => χ a * z) '' E))) ≫ F.map m.hom =
      F.map m.hom ≫ F.map (R.map (C.orbitProjector E)) := by
    have h := congrArg F.map (sheetRealIso_projector C U
      (orbitTestOpen_subset C X t V ht) hinfty β hβ heq χ a E)
    simpa only [Functor.map_comp] using h
  have he (D : Set (CommGroup.primaryComponent Circle p)) :
      ambientOrbitProjector T C X t D ≫ e.hom =
        e.hom ≫ F.map (R.map (C.orbitProjector D)) :=
    orbitOpenModelIso_naturality T C X t (C.orbitProjector D)
  have h := transferIntertwiner e
    (ambientOrbitProjector T C X t ((fun z => χ a * z) '' E))
    (ambientOrbitProjector T C X t E)
    (F.map (R.map (C.orbitProjector ((fun z => χ a * z) '' E))))
    (F.map (R.map (C.orbitProjector E))) (F.map m.hom) (he _) (he _) hm
  simpa only [ambientSheetIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    F, m, e, U, Functor.comp_map, Chart.orbitObject, Category.assoc] using h

/-- The full inclusion retains the exact ambient formula of the native
sheet automorphism. -/
theorem nativeSheetIso_map {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeSheetIso T C X t ht hinfty β hβ χ a).hom =
      (orbitToNativeIso T C X t).inv ≫
        (ambientSheetIso T C X t ht hinfty β hβ χ a).hom ≫
        (orbitToNativeIso T C X t).hom := by
  simp only [nativeSheetIso, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- The actual native sheet automorphism already has every required
canonical projector intertwining identity, before pairing preservation. -/
theorem nativeSheetIso_projector {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeProjector T C X t ((fun z => χ a * z) '' E) ≫
        (nativeSheetIso T C X t ht hinfty β hβ χ a).hom =
      (nativeSheetIso T C X t ht hinfty β hβ χ a).hom ≫ nativeProjector T C X t E := by
  exact nativeProjector_conjugacy T C X t (χ a)
    (nativeSheetIso T C X t ht hinfty β hβ χ a).hom
    (ambientSheetIso T C X t ht hinfty β hβ χ a).hom
    (nativeSheetIso_map T C X t ht hinfty β hβ χ a)
    (ambientSheetIso_projector T C X t ht hinfty β hβ heq χ a) E

/-- Pairing preservation for the specified native multiplier completes all
isometry and canonical-projector content of the frozen conclusion at a test. -/
theorem sheetConjugacy_atTest_of_nativePreserves {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]
    (S : SpectralData T C X t) {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k))
    (hpres : (nativeSheetIso T C X t ht hinfty β hβ χ a).hom ≫
        (spectralForm T C X t).pairing.hom ≫
        (T.localTheory.duality (puncture X (t C.infinity))).map
          (nativeSheetIso T C X t ht hinfty β hβ χ a).hom =
      (spectralForm T C X t).pairing.hom) :
    let A := elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
      (spectralForm T C X t)
    ∃ f : A.Isometry A, ∀ E : Set (CommGroup.primaryComponent Circle p),
      S.projectors.projector ((fun z => χ a * z) '' E) ≫ f.iso.hom =
        f.iso.hom ≫ S.projectors.projector E := by
  let A := elementaryForm (T.localTheory.duality (puncture X (t C.infinity)))
    (spectralForm T C X t)
  let u := nativeSheetIso T C X t ht hinfty β hβ χ a
  let f : A.Isometry A := ⟨u, hpres⟩
  refine ⟨f, fun E => ?_⟩
  have hD : S.projectors.projector ((fun z => χ a * z) '' E) =
      nativeProjector T C X t ((fun z => χ a * z) '' E) := S.projector_eq _
  have hE : S.projectors.projector E = nativeProjector T C X t E := S.projector_eq E
  exact (congrArg (fun v => v ≫ u.hom) hD).trans
    ((nativeSheetIso_projector T C X t ht hinfty β hβ heq χ a E).trans
      (congrArg (fun v => u.hom ≫ v) hE.symm))

end
end Submission.Obl.hs304_sheet_projector_conjugacy
