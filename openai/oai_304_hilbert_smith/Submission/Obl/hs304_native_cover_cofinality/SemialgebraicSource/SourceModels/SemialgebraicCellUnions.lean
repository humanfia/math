-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/SemialgebraicCellUnions.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/SemialgebraicCellUnions.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/SemialgebraicCellUnions.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.SemialgebraicCellConstants
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteClosedCover

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance cellUnionsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cellUnionsSemialgebraicNonempty (d : ℕ) :
    (semialgebraicGenerators d).Nonempty := ⟨0, Or.inl rfl⟩
local instance cellUnionsSemialgebraicTriangulated (d : ℕ) :
    (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance cellUnionsSemialgebraicIsoClosed (d : ℕ) :
    (semialgebraicObjects d).IsClosedUnderIsomorphisms := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance cellUnionsPushShift {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (derivedPush q).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance
local instance cellUnionsPushTriangulated {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (derivedPush q).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance

/-- Finite closed unions of compact halfspace cells preserve the ACTUAL
semialgebraic supported-constant direct-image property. -/
theorem semialgebraic_supported_cell_union {N d : ℕ} {ι : Type*}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset ι) (A : ι → Set (Fin N → ℝ))
    (hA : ∀ i ∈ s, IsCompact (A i) ∧ HasFiniteHalfspaces (A i))
    (hAK : (⋃ i ∈ s, A i) ⊆ K.space)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space)
        ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' (⋃ i ∈ s, A i)))) := by
  let X := TopCat.of ↥K.space
  let q : X ⟶ (TestSpace.sphere d).top := TopCat.ofHom f
  let P : ObjectProperty (Ambient X) := (semialgebraicObjects d).inverseImage (derivedPush q)
  have : P.IsTriangulated := by dsimp [P]; infer_instance
  have : P.IsClosedUnderIsomorphisms := by dsimp [P]; infer_instance
  let Q : Set (Fin N → ℝ) → Prop := fun B => B ⊆ K.space →
    P (subsetCoefficientComplex X ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' B))
  let C : Set (Set (Fin N → ℝ)) := {B | IsCompact B ∧ HasFiniteHalfspaces B}
  apply Submission.Obl.hs304_semialgebraic_sphere_duality.finite_union_of_intersection_closed
    Q C (fun B hB => hB.1.isClosed) ?_ ?_ ?_ ?_ s A hA hAK
  · intro B hB D hD
    exact ⟨hB.1.inter_right hD.1.isClosed, hB.2.inter hD.2⟩
  · intro B hB hBK
    exact semialgebraic_supported_cell_constant K B hBK hB.2 hB.1 f hf
  · intro hzero
    exact semialgebraic_supported_cell_constant K ∅ hzero hasFiniteHalfspaces_empty isCompact_empty f hf
  · intro B D hB hD hPB hPD hPBD hBDK
    have hBK : B ⊆ K.space := Set.subset_union_left.trans hBDK
    have hDK : D ⊆ K.space := Set.subset_union_right.trans hBDK
    simpa only [Set.preimage_union, Set.preimage_inter] using
      subsetCoefficientComplex_union X P
        ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' B)
        ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' D)
        (hB.preimage continuous_subtype_val) (hD.preimage continuous_subtype_val)
        (hPB hBK) (hPD hDK) (hPBD (Set.inter_subset_left.trans hBK))

theorem semialgebraic_supported_cell_cover {N d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (C : Set (Fin N → ℝ)) (hCK : C ⊆ K.space)
    (hC : ∃ A : Finset (Set (Fin N → ℝ)),
      (∀ T ∈ A, IsCompact T ∧ HasFiniteHalfspaces T) ∧ (⋃ T ∈ A, T) = C)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space)
        ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' C))) := by
  obtain ⟨A, hA, rfl⟩ := hC
  exact semialgebraic_supported_cell_union K A id hA hCK f hf

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
