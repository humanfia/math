import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology
variable {X Z P : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace P]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.homeomorph_mem_iff_of_fixed_compl, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:12-22, lib 73afa41051ce.
lemma homeomorph_mem_iff_of_fixed_compl (h : Z ≃ₜ Z) {K : Set Z}
    (hfix : ∀ x, x ∉ K → h x = x) (x : Z) : h x ∈ K ↔ x ∈ K := by
  constructor
  · intro hx
    by_contra hn
    exact hn ((hfix x hn) ▸ hx)
  · intro hx
    by_contra hn
    have he := hfix (h x) hn
    have hh : h x = x := h.injective he
    exact hn (hh.symm ▸ hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendFun, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:24-27, lib 73afa41051ce.
/-- A chart conjugate, with the identity as its value outside the chart. -/
def chartExtendFun (e : OpenPartialHomeomorph X Z) (f : Z → Z) (x : X) : X := by
  classical
  exact if x ∈ e.source then e.symm (f (e x)) else x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendFun_of_mem, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:29-31, lib 73afa41051ce.
lemma chartExtendFun_of_mem {e : OpenPartialHomeomorph X Z} {f : Z → Z}
    {x : X} (hx : x ∈ e.source) : chartExtendFun e f x = e.symm (f (e x)) := by
  simp [chartExtendFun, hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendFun_of_not_mem, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:33-35, lib 73afa41051ce.
lemma chartExtendFun_of_not_mem {e : OpenPartialHomeomorph X Z} {f : Z → Z}
    {x : X} (hx : x ∉ e.source) : chartExtendFun e f x = x := by
  simp [chartExtendFun, hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendFun_eq_self_of_not_mem_support, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:37-43, lib 73afa41051ce.
lemma chartExtendFun_eq_self_of_not_mem_support {e : OpenPartialHomeomorph X Z}
    {f : Z → Z} {K : Set Z} (hfix : ∀ y, y ∉ K → f y = y) {x : X}
    (hx : x ∉ e.symm '' K) : chartExtendFun e f x = x := by
  by_cases hxs : x ∈ e.source
  · have heK : e x ∉ K := fun h => hx ⟨e x, h, e.left_inv hxs⟩
    rw [chartExtendFun_of_mem hxs, hfix _ heK, e.left_inv hxs]
  · exact chartExtendFun_of_not_mem hxs

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendFun_map_source, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:45-49, lib 73afa41051ce.
lemma chartExtendFun_map_source {e : OpenPartialHomeomorph X Z} {f : Z → Z}
    (hf : MapsTo f e.target e.target) {x : X} (hx : x ∈ e.source) :
    chartExtendFun e f x ∈ e.source := by
  rw [chartExtendFun_of_mem hx]
  exact e.map_target (hf (e.map_source hx))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendFun_apply_chart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:51-54, lib 73afa41051ce.
lemma chartExtendFun_apply_chart {e : OpenPartialHomeomorph X Z} {f : Z → Z}
    (hf : MapsTo f e.target e.target) {x : X} (hx : x ∈ e.source) :
    e (chartExtendFun e f x) = f (e x) := by
  rw [chartExtendFun_of_mem hx, e.right_inv (hf (e.map_source hx))]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.continuous_chartExtendFun, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:56-86, lib 73afa41051ce.
/-- Joint continuity survives chart extension when all supports have one compact
buffer contained in the target. -/
theorem continuous_chartExtendFun [T2Space X] {e : OpenPartialHomeomorph X Z}
    {f : P → Z → Z} {K : Set Z} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hf : Continuous (fun p : P × Z => f p.1 p.2))
    (hmap : ∀ p, MapsTo (f p) e.target e.target)
    (hfix : ∀ p y, y ∉ K → f p y = y) :
    Continuous (fun p : P × X => chartExtendFun e (f p.1) p.2) := by
  have hC : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  rw [continuous_iff_continuousAt]
  intro px
  by_cases hx : px.2 ∈ e.source
  · have he : ContinuousAt (fun p : P × X => e p.2) px :=
      (e.continuousAt hx).comp continuous_snd.continuousAt
    have hff : ContinuousAt (fun p : P × X => f p.1 (e p.2)) px :=
      hf.continuousAt.comp (continuous_fst.continuousAt.prodMk he)
    have hc : ContinuousAt (fun p : P × X => e.symm (f p.1 (e p.2))) px :=
      (e.symm.continuousAt (hmap px.1 (e.map_source hx))).comp
        (f := fun p : P × X => f p.1 (e p.2)) hff
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)]
      with p hp
    exact chartExtendFun_of_mem hp
  · have hn : px.2 ∉ e.symm '' K := by
      rintro ⟨y, hy, heq⟩
      exact hx (heq ▸ e.map_target (hKt hy))
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hn)]
      with p hp
    exact chartExtendFun_eq_self_of_not_mem_support (hfix p.1) hp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.homeomorph_mapsTo_of_fixed_compl, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:88-94, lib 73afa41051ce.
lemma homeomorph_mapsTo_of_fixed_compl {e : OpenPartialHomeomorph X Z} (h : Z ≃ₜ Z)
    {K : Set Z} (hKt : K ⊆ e.target) (hfix : ∀ y, y ∉ K → h y = y) :
    MapsTo h e.target e.target := by
  intro y hy
  by_cases hyK : y ∈ K
  · exact hKt ((homeomorph_mem_iff_of_fixed_compl h hfix y).mpr hyK)
  · simpa only [hfix y hyK] using hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendFun_inverse, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:96-102, lib 73afa41051ce.
lemma chartExtendFun_inverse {e : OpenPartialHomeomorph X Z} (h : Z ≃ₜ Z)
    (hm : MapsTo h e.target e.target) (x : X) :
    chartExtendFun e h.symm (chartExtendFun e h x) = x := by
  by_cases hx : x ∈ e.source
  · rw [chartExtendFun_of_mem (chartExtendFun_map_source hm hx),
      chartExtendFun_apply_chart hm hx, h.symm_apply_apply, e.left_inv hx]
  · rw [chartExtendFun_of_not_mem hx, chartExtendFun_of_not_mem hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.chartExtendHomeomorph, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartExtension.lean:104-119, lib 73afa41051ce.
/-- Extension as an actual homeomorphism, retaining the explicit conjugation formula. -/
def chartExtendHomeomorph [T2Space X] (e : OpenPartialHomeomorph X Z) (h : Z ≃ₜ Z)
    {K : Set Z} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hfix : ∀ y, y ∉ K → h y = y) : X ≃ₜ X := by
  have hfixi : ∀ y, y ∉ K → h.symm y = y := fun y hy =>
    h.symm_apply_eq.mpr (hfix y hy).symm
  have hm := homeomorph_mapsTo_of_fixed_compl h hKt hfix
  have hmi := homeomorph_mapsTo_of_fixed_compl h.symm hKt hfixi
  refine ⟨⟨chartExtendFun e h, chartExtendFun e h.symm,
    chartExtendFun_inverse h hm, chartExtendFun_inverse h.symm hmi⟩, ?_, ?_⟩
  · have hc := continuous_chartExtendFun (P := Unit) hK hKt
      (h.continuous.comp continuous_snd) (fun _ => hm) (fun _ => hfix)
    exact hc.comp ((continuous_const : Continuous (fun _ : X => ())).prodMk continuous_id)
  · have hc := continuous_chartExtendFun (P := Unit) hK hKt
      (h.symm.continuous.comp continuous_snd) (fun _ => hmi) (fun _ => hfixi)
    exact hc.comp ((continuous_const : Continuous (fun _ : X => ())).prodMk continuous_id)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
