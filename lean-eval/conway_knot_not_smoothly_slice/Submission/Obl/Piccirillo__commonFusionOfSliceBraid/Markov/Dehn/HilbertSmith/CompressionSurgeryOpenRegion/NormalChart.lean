import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:7-12, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
/-- A local product chart that identifies a closed side and its boundary. -/
structure SideChart {E : Type*} [TopologicalSpace E] (S K : Set E) where
  map : C(ℂ × ℝ, E)
  isOpenEmbedding_map : IsOpenEmbedding map
  surface_iff : ∀ q, map q ∈ S ↔ q.2 = 0
  side_iff : ∀ q, map q ∈ K ↔ 0 ≤ q.2

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
open Set Topology Metric
namespace SideChart
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:18-19, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
def core (c : SideChart S K) : C(ℂ, S) :=
  ⟨fun z => ⟨c.map (z, 0), (c.surface_iff _).2 rfl⟩, by fun_prop⟩

end SideChart
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
open Set Topology Metric
namespace SideChart
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_injective, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:21-23, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
theorem core_injective (c : SideChart S K) : Function.Injective c.core := by
  intro z w h
  exact congrArg Prod.fst (c.isOpenEmbedding_map.injective (congrArg Subtype.val h))

end SideChart
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
open Set Topology Metric
namespace SideChart
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_image, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:25-34, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
theorem core_image (c : SideChart S K) (U : Set ℂ) :
    c.core '' U = Subtype.val ⁻¹' (c.map '' (U ×ˢ (univ : Set ℝ))) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z, 0), ⟨hz, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, h⟩
    have ht : t = 0 := (c.surface_iff _).1 (h ▸ x.property)
    subst t
    exact ⟨z, hz, Subtype.ext h⟩

end SideChart
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
open Set Topology Metric
namespace SideChart
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_openEmbedding, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:36-42, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
theorem core_openEmbedding (c : SideChart S K) : IsOpenEmbedding c.core := by
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨c.core.continuous, c.core_injective, ?_⟩
  intro U hU
  rw [c.core_image]
  exact (c.isOpenEmbedding_map.isOpenMap _ (hU.prod isOpen_univ)).preimage
    continuous_subtype_val

end SideChart
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.LocallyCollared, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:54-56, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
/-- A fixed closed side has a product chart at every boundary point. -/
def LocallyCollared {E : Type*} [TopologicalSpace E] (S K : Set E) : Prop :=
  ∀ x : S, ∃ c : SideChart S K, c.map (0, 0) = x

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_compression_surgery_open_region
end

end
