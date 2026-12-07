-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/RegionRestrictionCells.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1196, Submission/Obl/hs304_translated_pole_localization_data/RegionRestrictionCells.lean.
-- Existing attribution follows; source-model APIs are imported from accepted o241.
-- Generalized from this LOT tree, o242/x1074 PoleRestrictionCells.lean (3834baac),
-- itself adapted from o194/x0978 337be569. The open region is now arbitrary.
import Submission.Obl.hs304_supported_global_region_contraction.RegionChartRestriction
import Submission.Obl.hs304_supported_global_region_contraction.CenteredModels
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffKernel
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetUnionTriangle
import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteClosedCover

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction.Region

open TopologicalSpace
open Submission.Obl.hs304_native_cover_cofinality
open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_semialgebraic_sphere_duality
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped ZeroObject

noncomputable section

variable {n : ℕ} (W : Opens (TestSpace.sphere n).top)

local instance regionCellsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance regionCellsGeneratorsNonempty  : (regionGenerators W).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance regionCellsChartTriangulated  : (regionObjects W).IsTriangulated := by
  dsimp [regionObjects]; infer_instance
local instance regionCellsChartIso  :
    (regionObjects W).IsClosedUnderIsomorphisms := by
  dsimp [regionObjects]; infer_instance
local instance regionCellsRestrictionShift  : (regionRestriction W).CommShift ℤ := by
  dsimp [regionRestriction]; infer_instance
local instance regionCellsRestrictionTriangulated  :
    (regionRestriction W).IsTriangulated := by
  dsimp [regionRestriction]; infer_instance
local instance regionCellsObjectsTriangulated  : (restrictionObjects W).IsTriangulated := by
  dsimp [restrictionObjects]; infer_instance
local instance regionCellsObjectsIso  :
    (restrictionObjects W).IsClosedUnderIsomorphisms := by
  dsimp [restrictionObjects]; infer_instance
local instance regionCellsPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by dsimp [derivedPush]; infer_instance
local instance regionCellsPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by dsimp [derivedPush]; infer_instance
local instance regionCellsPushTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by dsimp [derivedPush]; infer_instance

/-- A supported source cell lying over the pole chart restricts into the
literal graph-generated chart category. -/
theorem restriction_supported_cell {m : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (f : C(↥K.space, (TestSpace.sphere n).top))
    (hf : PolynomialSet (Fin m ⊕ Fin (n + 1)) (sphereGraph K f))
    (s : Set (Fin m → ℝ)) (hsk : s ⊆ K.space)
    (hs : HasFiniteHalfspaces s) (hk : IsCompact s)
    (hchart : ∀ y : s, f ⟨y.val, hsk y.property⟩ ∈ W) :
    restrictionObjects W ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space)
        ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' s))) := by
  let X := TopCat.of ↥K.space
  let A : Set X := (Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' s
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact (restrictionObjects W).prop_of_isZero
      ((derivedPush (TopCat.ofHom f)).map_isZero (subsetCoefficientComplex_empty_isZero X))
  · let g := (⟨fun y => ⟨f ⟨y.val, hsk y.property⟩, hchart y⟩, by fun_prop⟩ : C(s, W))
    have hg : regionObjects W ((derivedPush (TopCat.ofHom g)).obj
        (realConstantComplex (TopCat.of s))) :=
      region_constant_image_of_halfspace W s hs hk hne g
        (polynomialSet_coordinateGraph_restrict K.space s (fun x i => (f x).val i)
          hsk (polynomialSet_of_finiteHalfspaces s hs) hf)
    let e : A ≃ₜ s :=
      Submission.Obl.hs304_compact_source_germ_calculus.Poly.nestedSubsetHomeomorph
        (TopCat.of (Fin m → ℝ)) K.space s hsk
    let gA : C(A, W) := g.comp (e : C(A, s))
    have hgA : regionObjects W ((derivedPush (TopCat.ofHom gA)).obj
        (realConstantComplex (TopCat.of A))) :=
      (regionObjects W).prop_of_iso
        (Submission.Obl.hs304_verdier_core_stability.constantImageIsoOfIso
          (TopCat.ofHom g) (TopCat.isoOfHomeo e) (TopCat.ofHom gA)
          (by ext x; rfl)).symm hg
    exact restriction_of_closed_source W X A
      (hk.isClosed.preimage continuous_subtype_val) f gA (fun _ => rfl) hgA

-- Finite-union bookkeeping follows this desk's attributed
-- SemialgebraicSource.SourceModels.SemialgebraicCellUnions (o173/x0756,
-- db2b3e7, originally o165/x0610/7f573f3), for the new restriction property.
/-- Closed finite cell covers retain the actual chart restriction property. -/
theorem restriction_supported_cell_union {m : ℕ} {ι : Type*}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (f : C(↥K.space, (TestSpace.sphere n).top))
    (hf : PolynomialSet (Fin m ⊕ Fin (n + 1)) (sphereGraph K f))
    (D : Set (Fin m → ℝ)) (hDK : D ⊆ K.space)
    (hchart : ∀ y : D, f ⟨y.val, hDK y.property⟩ ∈ W)
    (s : Finset ι) (A : ι → Set (Fin m → ℝ))
    (hA : ∀ i ∈ s, IsCompact (A i) ∧ HasFiniteHalfspaces (A i))
    (hAD : (⋃ i ∈ s, A i) ⊆ D) :
    restrictionObjects W ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space)
        ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' (⋃ i ∈ s, A i)))) := by
  let X := TopCat.of ↥K.space
  let P := (restrictionObjects W).inverseImage (derivedPush (TopCat.ofHom f))
  have : P.IsTriangulated := by dsimp [P]; infer_instance
  have : P.IsClosedUnderIsomorphisms := by dsimp [P]; infer_instance
  let Q : Set (Fin m → ℝ) → Prop := fun B => B ⊆ D →
    P (subsetCoefficientComplex X ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' B))
  let C : Set (Set (Fin m → ℝ)) := {B | IsCompact B ∧ HasFiniteHalfspaces B}
  apply finite_union_of_intersection_closed Q C (fun B hB => hB.1.isClosed)
    ?_ ?_ ?_ ?_ s A hA hAD
  · intro B hB E hE
    exact ⟨hB.1.inter_right hE.1.isClosed, hB.2.inter hE.2⟩
  · intro B hB hBD
    exact restriction_supported_cell W K f hf B (hBD.trans hDK) hB.2 hB.1
      (fun y => hchart ⟨y.val, hBD y.property⟩)
  · intro _
    exact P.prop_of_isZero (subsetCoefficientComplex_empty_isZero X)
  · intro B E hB hE hPB hPE hPBE hBED
    have hBD : B ⊆ D := Set.subset_union_left.trans hBED
    have hED : E ⊆ D := Set.subset_union_right.trans hBED
    simpa only [Set.preimage_union, Set.preimage_inter] using
      subsetCoefficientComplex_union X P
        ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' B)
        ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' E)
        (hB.preimage continuous_subtype_val) (hE.preimage continuous_subtype_val)
        (hPB hBD) (hPE hED) (hPBE (Set.inter_subset_left.trans hBD))

theorem restriction_supported_cell_cover {m : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (f : C(↥K.space, (TestSpace.sphere n).top))
    (hf : PolynomialSet (Fin m ⊕ Fin (n + 1)) (sphereGraph K f))
    (D : Set (Fin m → ℝ)) (hDK : D ⊆ K.space)
    (hchart : ∀ y : D, f ⟨y.val, hDK y.property⟩ ∈ W)
    (hD : ∃ A : Finset (Set (Fin m → ℝ)),
      (∀ s ∈ A, IsCompact s ∧ HasFiniteHalfspaces s) ∧ (⋃ s ∈ A, s) = D) :
    restrictionObjects W ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space)
        ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' D))) := by
  obtain ⟨A, hA, hAD⟩ := hD
  have h := restriction_supported_cell_union W K f hf D hDK hchart A id hA
    (by simpa only [id_eq, hAD] using Set.Subset.refl D)
  simpa only [id_eq, hAD] using h

/-- The same actual source kernel used for a cutoff retains chart
restriction whenever its two closed pieces do. -/
theorem restriction_kernel_of_closed_pieces {X : TopCat.{0}} 
    (f : C(X, (TestSpace.sphere n).top)) (C U : Set X) (hB : IsClosed (C \ U))
    (hC : restrictionObjects W ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex X C)))
    (hboundary : restrictionObjects W ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex X (C \ U)))) :
    restrictionObjects W ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.cutoffCoefficientComplex X C U)) := by
  let r := Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientRestriction
    ℝ X C (C \ U) Set.sdiff_subset
  haveI : Epi r :=
    Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientRestriction_epi
      ℝ X C (C \ U) Set.sdiff_subset hB
  have hS : (ShortComplex.kernelSequence r).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact r
      mono_f := by change Mono (kernel.ι r); infer_instance
      epi_g := by change Epi r; infer_instance }
  let P := (restrictionObjects W).inverseImage (derivedPush (TopCat.ofHom f))
  have : P.IsTriangulated := by dsimp [P]; infer_instance
  have : P.IsClosedUnderIsomorphisms := by dsimp [P]; infer_instance
  exact triangulated_property_of_shortExact P hS hC hboundary

end

end Submission.Obl.hs304_supported_global_region_contraction.Region
