-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/DerivedClosedSupport.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0605, commit 3a2c572faf9891ff4215f301304d2208190d9389;
-- Submission/Obl/hs304_local_exclusion/DerivedClosedSupport.lean. Uses the attributed x0100 dependencies beside this file.
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.SupportReconstruction
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedEmbeddings
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedStalkDetection
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks
import Submission.Lib.HS304DerivedSheaves.DerivedAcyclicComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Reconstruction through the actual derived closed-embedding adjunction. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

variable {K : Type} [Field K] {X Y : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- The actual derived inverse image computes stalks along the underlying map. -/
def derivedPullbackStalkNatIso (i : X ⟶ Y) (x : X) :
    (sheafStalk (K := K) (i x)).rightDerivedFunctorPlus ≅
      Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) i ⋙
        (sheafStalk (K := K) x).rightDerivedFunctorPlus :=
  Submission.Lib.HS304DerivedSheaves.derivedPlusNatIso
    (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso (K := K) i x) ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedCompositionIsoOfExactRight
      (TopCat.Sheaf.pullback (ModuleCat.{0} K) i) (sheafStalk (K := K) x)

/-- Inverse image vanishes exactly when all stalks along its image vanish. -/
theorem derivedPullback_isZero_iff_stalks (i : X ⟶ Y)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y)) :
    IsZero ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) i).obj A) ↔
      ∀ x : X, IsZero ((sheafStalk (K := K) (i x)).rightDerivedFunctorPlus.obj A) := by
  rw [Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedSheaf_isZero_iff_derivedStalks]
  constructor
  · intro h x
    exact (h x).of_iso ((derivedPullbackStalkNatIso (K := K) i x).app A)
  · intro h x
    exact (h x).of_iso ((derivedPullbackStalkNatIso (K := K) i x).app A).symm

/-- A derived sheaf whose derived stalks vanish off a closed subspace is
recovered by the specified inverse-image/direct-image adjunction unit. -/
theorem derived_unit_isIso_of_supported (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y))
    (hA : ∀ y : Y, y ∉ Set.range i →
      IsZero ((sheafStalk (K := K) y).rightDerivedFunctorPlus.obj A)) :
    IsIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := K) i).unit.app A) := by
  letI := Embeddings.derivedInducingCounit_isIso K i hi.isEmbedding.isInducing
  apply SupportReconstruction.unit_isIso_of_detection
    (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := K) i)
    i (fun y => (sheafStalk (K := K) y).rightDerivedFunctorPlus)
    (fun x => (sheafStalk (K := K) x).rightDerivedFunctorPlus)
  · intro B C f hf
    exact (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedSheaf_isIso_iff_derivedStalks f).mpr hf
  · intro x
    exact derivedPullbackStalkNatIso i x
  · intro y hy B
    exact Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedPushforward_stalk_isZero_of_not_mem_range i hi.isClosed_range B y hy
  · exact hA

/-- The actual derived unit is invertible exactly on objects supported on the image. -/
theorem derived_unit_isIso_iff_supported (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y)) :
    IsIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := K) i).unit.app A) ↔
    ∀ y : Y, y ∉ Set.range i →
      IsZero ((sheafStalk (K := K) y).rightDerivedFunctorPlus.obj A) := by
  constructor
  · intro h y hy
    let := h
    exact IsZero.of_iso
      (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedPushforward_stalk_isZero_of_not_mem_range i hi.isClosed_range
        ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) i).obj A) y hy)
      (asIso ((sheafStalk (K := K) y).rightDerivedFunctorPlus.map
        ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
          (R := K) i).unit.app A)))
  · exact derived_unit_isIso_of_supported i hi A

/-- The reconstruction isomorphism is the actual adjunction unit. -/
def supportedDerivedIso (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y))
    (hA : ∀ y : Y, y ∉ Set.range i →
      IsZero ((sheafStalk (K := K) y).rightDerivedFunctorPlus.obj A)) :
    A ≅ (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) i).obj
      ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) i).obj A) := by
  letI := derived_unit_isIso_of_supported i hi A hA
  exact asIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
    (R := K) i).unit.app A)

/-- The essential image is characterized by actual derived stalk vanishing. -/
theorem derived_essImage_iff_supported (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y)) :
    (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) i).essImage A ↔
    ∀ y : Y, y ∉ Set.range i →
      IsZero ((sheafStalk (K := K) y).rightDerivedFunctorPlus.obj A) := by
  constructor
  · rintro ⟨B, ⟨e⟩⟩ y hy
    exact IsZero.of_iso
      (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.derivedPushforward_stalk_isZero_of_not_mem_range i hi.isClosed_range B y hy)
      ((sheafStalk (K := K) y).rightDerivedFunctorPlus.mapIso e).symm
  · intro hA
    exact ⟨(Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) i).obj A,
      ⟨(supportedDerivedIso i hi A hA).symm⟩⟩

/-- Cohomology-sheaf support suffices for the same canonical reconstruction. -/
theorem derived_unit_isIso_of_cohomology_supported (i : X ⟶ Y)
    (hi : Topology.IsClosedEmbedding i)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y))
    (hA : ∀ y : Y, y ∉ Set.range i → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) y).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).obj A))) :
    IsIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := K) i).unit.app A) :=
  derived_unit_isIso_of_supported i hi A (fun y hy =>
    (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.exactDerived_isZero_iff_image_homology (sheafStalk (K := K) y) A).mpr (hA y hy))

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport
