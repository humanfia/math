import Submission.Obl.hs304_concrete_character_measures.UniformSheetTransport
import Submission.Obl.hs304_sheet_projector_conjugacy.SheetSourceInterface
import Submission.Obl.hs304_sheet_projector_conjugacy.AmbientConjugacy
import Submission.Obl.hs304_concrete_character_measures.NearPairingRestriction
import Submission.Obl.hs304_concrete_character_measures.NearSheetAssembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

namespace Submission.Obl.hs304_concrete_character_measures
namespace Sheet

open Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheetGeometry

noncomputable section

local instance uniformNearDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance uniformNearTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance uniformNearLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)]
    {n : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ n))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ n)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ n))

/-- Canonical source transport gives exact pairing preservation as a germ
near the ENTIRE complement of any marked-point neighborhood on the sphere. -/
theorem sheetAgreeNear_of_source_transport
    (e : sheetTargetFunctor T C h ≅ sheetSourceFunctor T C h)
    (hu : (Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom =
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          (sourceSheetPhase C h ht hinfty β hβ χ a)).hom ≫ e.inv.app (spherePlane T).obj)
    (O : Opens (TestSpace.sphere (2 * j + 3)).top) (hb : h C.infinity ∈ O) :
    let X := TestSpace.sphere (2 * j + 3)
    let u := Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso T C X h ht hinfty β hβ χ a
    AgreeNear T X O (h C.infinity)
      (u.hom ≫ (spectralForm T C X h).pairing.hom ≫
        (T.localTheory.duality (puncture X (h C.infinity))).map u.hom)
      (spectralForm T C X h).pairing.hom := by
  let X := TestSpace.sphere (2 * j + 3)
  let b := h C.infinity
  let Y := puncture X b
  let k := punctureInclusion X b
  let f := C.testMap X h
  let K : Set Y.top := {y | k y ∉ O}
  have himage : k '' K = (O : Set X.top)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxb : x ≠ b := by
        intro hxb
        exact hx (hxb.symm ▸ hb)
      exact ⟨⟨x, by change x ≠ b; exact hxb⟩, hx, rfl⟩
  letI : CompactSpace X.top := (sphereTest (2 * j + 3)).compact
  have hf := sphereSourceMap_proper (2 * j + 3) X f
  have hK : IsCompact (f ⁻¹' (k '' K)) := by
    rw [himage]
    exact hf.isCompact_preimage O.isOpen.isClosed_compl.isCompact
  letI : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have hphase := sourceSheetLabel_phase C h ht hinfty β hβ χ a
  have hu' : (Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso T C X h ht hinfty β hβ χ a).hom =
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          ((sourceSheetLabel C h ht hinfty β hβ).map
            (fun q => ((χ (a * q) : CommGroup.primaryComponent Circle p) : Circle)))).hom ≫
          e.inv.app (spherePlane T).obj := by
    exact hu.trans (congrArg (fun v : LocallyConstant (sourceOpen C h) Circle =>
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h) v).hom ≫
          e.inv.app (spherePlane T).obj) hphase.symm)
  obtain ⟨W, hW, hpres⟩ := sourcePhase_preserves_on_neighborhood T X Y (sourceOpen C h)
    f (sheetSourceProjection C h) k hf (sheetSourceProjection_proper C h)
    (punctureInclusion_open X b) (sheetSourceProjection_pullback C h)
    (sourceSheetLabel C h ht hinfty β hβ)
    (fun q => ((χ (a * q) : CommGroup.primaryComponent Circle p) : Circle))
    (sheetSource_fiber_subset C h) e
    (Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso T C X h ht hinfty β hβ χ a).hom hu' K hK
  apply agreeNear_pairing_of_restricted_preservation T X O b (openSpace Y W)
    (localOpenInclusion Y W) (localOpenInclusion_open Y W) _
    (spectralForm T C X h) (Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso T C X h ht hinfty β hβ χ a).hom hpres
  intro x hx
  have hxb : x ≠ b := by
    intro hxb
    exact hx (hxb.symm ▸ hb)
  let y : Y.top := ⟨x, by change x ≠ b; exact hxb⟩
  have hy : y ∈ K := hx
  exact ⟨⟨y, hW hy⟩, rfl⟩

/-- A source-transport identity supplies precisely the parent near-sheet
isomorphism and ALL pinned projector identities at this sheet test. -/
theorem sheetNearConjugacy_atTest_of_source_transport
    (S : SpectralData T C (TestSpace.sphere (2 * j + 3)) h)
    (heq : ∀ (c : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd c w) = β w + PadicInt.toZModPow n c)
    (e : sheetTargetFunctor T C h ≅ sheetSourceFunctor T C h)
    (hu : (Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom =
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          (sourceSheetPhase C h ht hinfty β hβ χ a)).hom ≫ e.inv.app (spherePlane T).obj) :
    ∃ (O : Opens (TestSpace.sphere (2 * j + 3)).top)
      (_hb : h C.infinity ∈ O) (_hc : ContractibleSpace O)
      (u : (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).obj ≅
        (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).obj),
      AgreeNear T (TestSpace.sphere (2 * j + 3)) O (h C.infinity)
        (u.hom ≫ (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).pairing.hom ≫
          (T.localTheory.duality (puncture (TestSpace.sphere (2 * j + 3))
            (h C.infinity))).map u.hom)
        (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).pairing.hom ∧
      ∀ E : Set (CommGroup.primaryComponent Circle p),
        S.projectors.projector ((fun z => χ a * z) '' E) ≫ u.hom =
          u.hom ≫ S.projectors.projector E := by
  let X := sphereTest (2 * j + 3)
  let b := h C.infinity
  let O := neighborhood X b
  let u := Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a
  refine ⟨O, mem_neighborhood X b, neighborhood_contractible X b, u,
    sheetAgreeNear_of_source_transport T C h ht hinfty β hβ χ a e hu O
      (mem_neighborhood X b), ?_⟩
  intro E
  rw [S.projector_eq, S.projector_eq]
  exact nativeSheetIso_projector T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ heq χ a E

end
end Sheet
end Submission.Obl.hs304_concrete_character_measures
