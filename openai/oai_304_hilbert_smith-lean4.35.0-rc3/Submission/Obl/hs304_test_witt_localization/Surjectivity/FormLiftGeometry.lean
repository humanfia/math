-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/FormLiftGeometry.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.GeometrySupport
import Submission.Obl.hs304_test_witt_localization.Surjectivity.NeighborRepair
import Submission.Obl.hs304_test_witt_localization.Surjectivity.PairingPush
import Submission.Obl.hs304_test_witt_localization.Surjectivity.TestCollapse
import Submission.Obl.hs304_open_support_localization_kernel
import Submission.Obl.hs304_proper_germ_quotient_identity

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_support_localization_kernel
open Submission.Lib.HS304TranslatedDuality

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X

/-- Collapse a compact cone support and repair its neighboring neutral cone
inside the actual point image. The result is an actual form lift. -/
theorem exists_form_lift_geometry (j : ℕ) (T : Geometry j) (hgerm : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    [(testObjects X.top).IsTriangulated]
    (C : Type 1) [Category.{1} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
    [Pretriangulated C] [HasBinaryBiproducts C] (E : Duality C) (hE : E.IsExact)
    (F : ExactDualityFunctor (T.duality X) E)
    (hF : F.functor.IsLocalization (openSupport X U i).trW)
    [Nonempty U.top] [ContractibleSpace U.top] (B : E.Form) :
    ∃ Q : (T.duality X).Form, Nonempty (B.Isometry (F.toDualityFunctor.mapForm Q)) := by
  letI := hF
  letI := F.additive
  letI := F.commShift
  letI : Linear ℝ (TestCategory X.top) := testLinear X.top
  -- Scalar restriction uses the Mathlib center construction also used in this LOT tree,
  -- o185/x0669 46e7ba9, NeutralLiftGeometry.lean.
  letI : Linear ℚ (TestCategory X.top) := Linear.ofRingMorphism
    ((Linear.toCatCenter ℝ (TestCategory X.top)).comp (algebraMap ℚ ℝ))
  letI := openSupport_triangulated X U i hi
  obtain ⟨A, p, hpsym, s, hp⟩ := exists_symmetric_pairing F.toDualityFunctor
    (openSupport X U i).trW B
  haveI := mapped_pairing_isIso F.toDualityFunctor p B s hp
  obtain ⟨N, n, v, hT⟩ := distinguished_cocone_triangle₁ p
  let S := Triangle.mk n p v
  have hFS : F.functor.mapTriangle.obj S ∈ distTriang C := F.distinguished S hT
  have hN : IsZero (F.functor.obj N) :=
    (F.functor.mapTriangle.obj S).isZero₁_of_isIso₂ hFS (by
      change IsIso (F.functor.map p)
      infer_instance)
  have hNopen := (Submission.hs304_open_support_localization_kernel X U i hi C
    F.functor F.additive hF N).mp hN
  obtain ⟨K, hK, hNK⟩ := hNopen
  obtain ⟨b, g, V, k, hk, hg, hgK, _hgU, _hhom, hVk, hgk, hpb⟩ :=
    exists_test_collapse_neighborhood X U i hi hK
  let G := geometryExactPush T X X g
  letI := G.commShift
  obtain ⟨c⟩ := Submission.hs304_proper_germ_quotient_identity j T hgerm X U i hi C E hE
    F hF g hg V k hk hVk hgk hpb
  let N₁ := G.functor.obj N
  let A₁ := G.functor.obj A
  let n₁ : N₁ ⟶ A₁ := G.functor.map n
  let p₁ : A₁ ⟶ (T.duality X).obj A₁ := G.functor.map p ≫ (G.compare A).hom
  let v₁ : (T.duality X).obj A₁ ⟶ N₁⟦(1 : ℤ)⟧ :=
    (G.compare A).inv ≫ G.functor.map v ≫ (G.functor.commShiftIso (1 : ℤ)).hom.app N
  have hp₁ : p₁ = ((T.duality X).eta A₁).hom ≫ (T.duality X).map p₁ := by
    dsimp only [p₁, A₁]
    rw [← map_pairing_transpose G.toDualityFunctor, ← hpsym]
  have hT₁ : Triangle.mk n₁ p₁ v₁ ∈ distTriang (TestCategory X.top) :=
    push_symmetric_triangle G n p v hT
  have hN₁ : IsZero (F.functor.obj N₁) := hN.of_iso (c.iso.app N)
  have hNpoint : SupportedIn X.top N₁.obj {i b} := by
    have h := geometryPush_supported T X X g N (i '' K) (hK.image i.continuous) hNK
    apply h.mono
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr (hgK u hu)
  let δ := -((shiftFunctor (TestCategory X.top) (1 : ℤ)).map n₁)
  have hrot : Triangle.mk p₁ v₁ δ ∈ distTriang (TestCategory X.top) :=
    rot_of_distTriang _ hT₁
  let β := symmetricConeForm (T.duality X) (T.exact X) p₁ hp₁ v₁ δ hrot
  have hβpoint : SupportedIn X.top β.obj.obj {i b} := by
    change SupportedIn X.top ((testInclusion X.top).obj (N₁⟦(1 : ℤ)⟧)) {i b}
    exact (hNpoint.shift 1).of_iso
      (((testInclusion X.top).commShiftIso (1 : ℤ)).app N₁).symm
  obtain ⟨L, hLpoint⟩ := exists_point_supported_neighbor_lagrangian T X (i b) β hβpoint
    (symmetricConeForm_neutral (T.duality X) (T.exact X) p₁ hp₁ v₁ δ hrot)
  have hLopen : openSupport X U i L.obj := by
    refine ⟨{b}, isCompact_singleton, ?_⟩
    intro x hx
    exact hLpoint x (by simpa only [Set.image_singleton] using hx)
  have hL : IsZero (F.functor.obj L.obj) :=
    (Submission.hs304_open_support_localization_kernel X U i hi C F.functor F.additive hF L.obj).mpr hLopen
  let s₁ : F.functor.obj A₁ ≅ B.obj := c.iso.app A ≪≫ s
  have hs₁ : F.functor.map p₁ ≫ (F.compare A₁).hom =
      s₁.hom ≫ B.pairing.hom ≫ E.map s₁.hom := by
    calc
      _ = (c.iso.app A).hom ≫ (F.functor.map p ≫ (F.compare A).hom) ≫
          E.map (c.iso.app A).hom := by
        have hc := compatibleIso_pairing (G.toDualityFunctor.comp F.toDualityFunctor)
          F.toDualityFunctor c p
        change F.functor.map (G.functor.map p) ≫
          (F.functor.map (G.compare A).hom ≫ (F.compare (G.functor.obj A)).hom) = _ at hc
        simpa only [p₁, A₁, Functor.map_comp, Category.assoc] using hc
      _ = (c.iso.app A).hom ≫ (s.hom ≫ B.pairing.hom ≫ E.map s.hom) ≫
          E.map (c.iso.app A).hom := by rw [hp]
      _ = _ := by simp only [s₁, Iso.trans_hom, E.map_comp, Category.assoc]
  have hβsquare : β.pairing.hom ≫ (neighborDuality (T.duality X) (T.exact X)).map v₁ =
      -(shiftFunctor (TestCategory X.top) (1 : ℤ)).map n₁ ≫
        (shiftFunctor (TestCategory X.top) (1 : ℤ)).map ((T.duality X).eta A₁).hom := by
    simpa only [δ, Preadditive.neg_comp] using
      symmetricConeForm_pairing_square (T.duality X) (T.exact X) p₁ hp₁ v₁ δ hrot
  exact form_lift_of_killed_neighbor_lagrangian (T.exact X) F n₁ p₁ v₁ hp₁ hT₁
    β.pairing β.symmetric hβsquare L hN₁ hL B s₁ hs₁

end
end Submission.Obl.hs304_test_witt_localization.Surjectivity
