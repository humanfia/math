import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:15-17, lib 73afa41051ce.
/-- Both directions of an open partial homeomorphism are smooth. -/
def IsSmoothChart (e : OpenPartialHomeomorph E F) : Prop :=
  ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace IsSmoothChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart.refl, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:21-22, lib 73afa41051ce.
lemma refl : IsSmoothChart (OpenPartialHomeomorph.refl E) :=
  ⟨contDiff_id.contDiffOn, contDiff_id.contDiffOn⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart.symm, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:24-25, lib 73afa41051ce.
lemma symm {e : OpenPartialHomeomorph E F} (he : IsSmoothChart e) :
    IsSmoothChart e.symm := ⟨he.2, he.1⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart.trans, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:27-31, lib 73afa41051ce.
lemma trans {e : OpenPartialHomeomorph E F} {f : OpenPartialHomeomorph F G}
    (he : IsSmoothChart e) (hf : IsSmoothChart f) : IsSmoothChart (e.trans f) := by
  constructor
  · exact hf.1.comp (he.1.mono inter_subset_left) (fun _ hx => hx.2)
  · exact he.2.comp (hf.2.mono inter_subset_left) (fun _ hx => hx.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart.trans', obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:33-38, lib 73afa41051ce.
lemma trans' {e : OpenPartialHomeomorph E F} {f : OpenPartialHomeomorph F G}
    (he : IsSmoothChart e) (hf : IsSmoothChart f) (h : e.target = f.source) :
    IsSmoothChart (e.trans' f h) := by
  constructor
  · exact hf.1.comp he.1 (fun _ hx => h ▸ e.map_source hx)
  · exact he.2.comp hf.2 (fun _ hx => h.symm ▸ f.map_target hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart.restrOpen, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:40-42, lib 73afa41051ce.
lemma restrOpen {e : OpenPartialHomeomorph E F} (he : IsSmoothChart e)
    (s : Set E) (hs : IsOpen s) : IsSmoothChart (e.restrOpen s hs) :=
  ⟨he.1.mono inter_subset_left, he.2.mono inter_subset_left⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.IsSmoothChart.of_homeomorph, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:44-45, lib 73afa41051ce.
lemma of_homeomorph (e : E ≃ₜ F) (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) :
    IsSmoothChart e.toOpenPartialHomeomorph := ⟨he.contDiffOn, hei.contDiffOn⟩

end IsSmoothChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothOver, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:51-55, lib 73afa41051ce.
/-- A map has a local smooth diffeomorphism expression after applying `q`.
Only the coordinate germ is specified; no global injectivity of `q` is assumed. -/
def SmoothOver (q : Y → E) (f : Y → Y) : Prop :=
  ∀ y, ∃ e : OpenPartialHomeomorph E E, IsSmoothChart e ∧ q y ∈ e.source ∧
    ∀ᶠ x in 𝓝 y, q (f x) = e (q x)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {Y : Type*} [TopologicalSpace Y]
namespace SmoothOver
variable {q : Y → E} {f g : Y → Y}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothOver.refl, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:60-62, lib 73afa41051ce.
lemma refl (q : Y → E) : SmoothOver q id := by
  intro y
  exact ⟨OpenPartialHomeomorph.refl E, IsSmoothChart.refl, trivial, Eventually.of_forall (fun _ => rfl)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SmoothOver.comp, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothOver.lean:64-74, lib 73afa41051ce.
lemma comp (hg : SmoothOver q g) (hf : SmoothOver q f) (hfc : Continuous f) :
    SmoothOver q (g ∘ f) := by
  intro y
  obtain ⟨e, hes, hye, heq⟩ := hf y
  obtain ⟨k, hks, hyk, hkq⟩ := hg (f y)
  have heqy : q (f y) = e (q y) := heq.self_of_nhds
  refine ⟨e.trans k, hes.trans hks, ⟨hye, ?_⟩, ?_⟩
  · change e (q y) ∈ k.source
    rwa [← heqy]
  filter_upwards [heq, hfc.continuousAt.eventually hkq] with x hx hxk
  exact hxk.trans (congrArg k hx)

end SmoothOver
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
