import Submission.Obl.hs304_concrete_character_measures.NearClassConjugacy

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance nearSheetDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance nearSheetTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance nearSheetLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The geometric condition sufficient for the integral sheet law: one
native coefficient iso intertwines the pinned family and preserves its
pairing near the complement of a contractible puncture neighborhood. -/
def NearSheetConjugacy {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (k : ℕ), 0 < k → ∀ (V : Set C.Orbit)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)),
    C.HasSheets k V → (∀ y : C.Orbit, y ∉ V → h y = h C.infinity) →
    ∀ (S : SpectralData T C (TestSpace.sphere (2 * j + 3)) h)
      (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ k)),
      ∃ (U : Opens (TestSpace.sphere (2 * j + 3)).top)
        (_hb : h C.infinity ∈ U) (_hc : ContractibleSpace U)
        (u : (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).obj ≅
          (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).obj),
        AgreeNear T (TestSpace.sphere (2 * j + 3)) U (h C.infinity)
          (u.hom ≫ (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).pairing.hom ≫
            (T.localTheory.duality (puncture (TestSpace.sphere (2 * j + 3))
              (h C.infinity))).map u.hom)
          (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).pairing.hom ∧
        ∀ E : Set (CommGroup.primaryComponent Circle p),
          S.projectors.projector ((fun z => χ a * z) '' E) ≫ u.hom =
            u.hom ≫ S.projectors.projector E

/-- The original stronger sheet isometry statement supplies this local
condition using the fixed contractible neighborhood. -/
theorem nearSheetConjugacy_of_sheetConjugacy {j : ℕ} (T : Geometry j)
    (hD : SheetConjugacy T) : NearSheetConjugacy T := by
  intro p hp C hmet k hk V h hsheets hcon S χ a
  obtain ⟨f, hf⟩ := hD p C k hk V h hsheets hcon S χ a
  let X := sphereTest (2 * j + 3)
  let b := h C.infinity
  let U := neighborhood X b
  have hb : b ∈ U := mem_neighborhood X b
  refine ⟨U, hb, neighborhood_contractible X b, f.iso, ?_, hf⟩
  have hpres : f.iso.hom ≫ (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).pairing.hom ≫
      (T.localTheory.duality (puncture (TestSpace.sphere (2 * j + 3)) b)).map f.iso.hom =
      (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).pairing.hom := f.preserves
  rw [hpres]
  exact AgreeNear.refl hb _

/-- The local condition implies the full integral sheet law for every
allowed localization system. -/
theorem integralSheetConjugacy_of_nearSheet {j : ℕ} (T : Geometry j)
    (L : LocalizationSystem T)
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (hD : NearSheetConjugacy T) : IntegralSheetConjugacy T L := by
  intro p hp C hmet k hk V h hsheets hcon S χ a E
  obtain ⟨U, hb, hc, u, hnear, hcomm⟩ := hD p C k hk V h hsheets hcon S χ a
  exact liftedClass_conjugate_of_agreeNear T L C (sphereTest (2 * j + 3)) h S
    hG U hb hc u hnear ((fun z => χ a * z) '' E) E (hcomm E)

/-- Full measure assembly from the local sheet condition, preserving the
frozen carrier and all integral measure laws. -/
theorem glue_of_nearSheet
    (hShared : ∀ (j : ℕ) (T : Geometry j),
      Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T TestSpace.point) →
        Submission.Lib.HS304SphereWittInputs.GermLocalization T ∧
          Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T)
    (hB : ∀ (j : ℕ) (T : Geometry j), SpectralExistence T)
    (hC : ∀ (j : ℕ) (T : Geometry j) (L : LocalizationSystem T), CompactCovariance T L)
    (hD : ∀ (j : ℕ) (T : Geometry j), NearSheetConjugacy T) :
    ∀ (j : ℕ) (T : Geometry j) (ρ : sphereGroup T →+ ℚ), IsSphereCoefficient T ρ →
      Submission.Lib.HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ := by
  intro j T ρ hρ
  have hPoint : Subsingleton
      (Submission.Lib.HS304SphereWittInputs.testWittGroup T TestSpace.point) :=
    ⟨fun x y => (geometry_point_wittGroup_eq_zero T x).trans
      (geometry_point_wittGroup_eq_zero T y).symm⟩
  obtain ⟨hG, hW⟩ := hShared j T hPoint
  obtain ⟨L⟩ := nonempty_localizationSystem T hG hW
  exact assemble_measures_of_integralSheet T L ρ hρ (hB j T) (hC j T L)
    (integralSheetConjugacy_of_nearSheet T L hG (hD j T))

end
end Submission.Obl.hs304_concrete_character_measures
