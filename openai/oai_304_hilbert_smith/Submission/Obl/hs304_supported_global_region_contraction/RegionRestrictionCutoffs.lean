-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/RegionRestrictionCutoffs.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1196, Submission/Obl/hs304_translated_pole_localization_data/RegionRestrictionCutoffs.lean.
-- Existing attribution follows; source-model APIs are imported from accepted o241.
-- Generalized from this LOT tree, o242/x1074 PoleRestrictionCutoffs.lean (3834baac),
-- itself adapted from o194/x0978 337be569. The open region is now arbitrary.
import Submission.Obl.hs304_supported_global_region_contraction.RegionRestrictionCells
import Submission.Obl.hs304_supported_global_region_contraction.RegionalSourceCutoffs
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.HalfspaceCutoff
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.SemialgebraicCellUnions
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SemialgebraicKernel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_supported_global_region_contraction.Region

open TopologicalSpace
open Submission.Obl.hs304_native_cover_cofinality
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_semialgebraic_sphere_duality
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped ZeroObject

noncomputable section

variable {n : ℕ} (W : Opens (TestSpace.sphere n).top)

local instance regionCutoffsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance regionCutoffsSphereT2  : T2Space (TestSpace.sphere n).top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
local instance regionCutoffsGeneratorsNonempty  : (regionGenerators W).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance regionCutoffsChartTriangulated  : (regionObjects W).IsTriangulated := by
  dsimp [regionObjects]; infer_instance
local instance regionCutoffsChartIso  :
    (regionObjects W).IsClosedUnderIsomorphisms := by
  dsimp [regionObjects]; infer_instance
local instance regionCutoffsChartRetracts  :
    (regionObjects W).IsStableUnderRetracts := by
  dsimp [regionObjects]; infer_instance
local instance regionCutoffsRestrictionShift  : (regionRestriction W).CommShift ℤ := by
  dsimp [regionRestriction]; infer_instance
local instance regionCutoffsRestrictionTriangulated  :
    (regionRestriction W).IsTriangulated := by
  dsimp [regionRestriction]; infer_instance
local instance regionCutoffsObjectsTriangulated  : (restrictionObjects W).IsTriangulated := by
  dsimp [restrictionObjects]; infer_instance
local instance regionCutoffsObjectsIso  :
    (restrictionObjects W).IsClosedUnderIsomorphisms := by
  dsimp [restrictionObjects]; infer_instance
local instance regionCutoffsObjectsRetracts  :
    (restrictionObjects W).IsStableUnderRetracts :=
  ⟨fun r hr => (regionObjects W).prop_of_retract (r.map (regionRestriction W)) hr⟩

-- The actual cutoff and neighbourhood below follow this desk's attributed
-- SemialgebraicSource.GeneratorCutoffs, from o173/x0756/db2b3e7. The extra
-- certificate is for this cutoff's actual inverse image in the pole chart.
/-- Every original generator has regional cutoffs whose actual chart
restrictions belong to the chart-generated thick category. -/
theorem restriction_generator_cutoffs {m : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere n).top))
    (hf : PolynomialSet (Fin m ⊕ Fin (n + 1)) (sphereGraph K f)) :
    Regional.HasCutoffs (restrictionObjects W) (W)
      ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) := by
  apply RegionalSource.generator_cutoffs (restrictionObjects W) (W) K hK f
  intro F V hF hFK hV hFV hVW
  obtain ⟨U, C, hU, hFU, hUC, hCV, hCc, hCK, hCcover, hBcover⟩ :=
    Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.Cutoff.exists_finite_polyhedron_halfspace_cutoff
      K hK F V hF hFK hV hFV
  have hBCK : C \ U ⊆ K.space := Set.sdiff_subset.trans hCK
  have hchartC : ∀ y : C, f ⟨y.val, hCK y.property⟩ ∈ W :=
    fun y => hVW ⟨y.val, hCK y.property⟩ (hCV y.property)
  have hchartB : ∀ y : ↥(C \ U), f ⟨y.val, hBCK y.property⟩ ∈ W :=
    fun y => hchartC ⟨y.val, y.property.1⟩
  refine ⟨U, C, hU, hFU, hUC, hCV, hCc,
    semialgebraic_supported_cell_cover K C hCK hCcover f hf,
    semialgebraic_supported_cell_cover K (C \ U) hBCK hBcover f hf, ?_⟩
  exact restriction_kernel_of_closed_pieces W (X := TopCat.of ↥K.space)  f
    ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' C)
    ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' U)
    ((hCc.isClosed.preimage continuous_subtype_val).sdiff hU)
    (restriction_supported_cell_cover W K f hf C hCK hchartC hCcover)
    (restriction_supported_cell_cover W K f hf (C \ U) hBCK hchartB hBcover)

/-- The actual restriction of every compactly supported semialgebraic
object in the pole complement belongs to the literal chart category. -/
theorem restriction_of_compact_support 
    (A : Ambient (TestSpace.sphere n).top) (hA : semialgebraicObjects n A)
    (S : Set (TestSpace.sphere n).top) (hS : IsCompact S) (hSU : S ⊆ W)
    (hAs : SupportedIn (TestSpace.sphere n).top A S) :
    regionObjects W ((regionRestriction W).obj A) := by
  apply Regional.property_of_compact_support (restrictionObjects W) (W)
    (semialgebraicGenerators n) ?_ A hA S hS hSU (W.isOpen) hAs
  intro B hB
  rcases hB with rfl | ⟨m, K, hK, f, hf, ⟨e⟩⟩
  · exact Regional.HasCutoffs.zero _ _
  · exact Regional.HasCutoffs.of_iso _ _ (restriction_generator_cutoffs W K hK f hf) e.symm

end

end Submission.Obl.hs304_supported_global_region_contraction.Region
