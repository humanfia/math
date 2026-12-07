import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ChartExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.contDiff_chartExtendFun, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothChartExtension.lean:16-43, lib 73afa41051ce.
theorem contDiff_chartExtendFun {e : OpenPartialHomeomorph E F} (he : IsSmoothChart e)
    {f : A → F → F} {K : Set F} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hf : ContDiff ℝ ∞ (fun p : A × F => f p.1 p.2))
    (hmap : ∀ a, MapsTo (f a) e.target e.target)
    (hfix : ∀ a x, x ∉ K → f a x = x) :
    ContDiff ℝ ∞ (fun p : A × E => chartExtendFun e (f p.1) p.2) := by
  have hC : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  rw [contDiff_iff_contDiffAt]
  intro px
  by_cases hx : px.2 ∈ e.source
  · have he' : ContDiffAt ℝ ∞ (fun p : A × E => e p.2) px :=
      (he.1.contDiffAt (e.open_source.mem_nhds hx)).comp px contDiffAt_snd
    have hff : ContDiffAt ℝ ∞ (fun p : A × E => f p.1 (e p.2)) px :=
      hf.contDiffAt.comp px (contDiffAt_fst.prodMk he')
    have hc : ContDiffAt ℝ ∞ (fun p : A × E => e.symm (f p.1 (e p.2))) px :=
      (he.2.contDiffAt (e.open_target.mem_nhds (hmap px.1 (e.map_source hx)))).comp px hff
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)]
      with p hp
    exact chartExtendFun_of_mem hp
  · have hn : px.2 ∉ e.symm '' K := by
      rintro ⟨y, hy, heq⟩
      exact hx (heq ▸ e.map_target (hKt hy))
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hn)]
      with p hp
    exact chartExtendFun_eq_self_of_not_mem_support (hfix p.1) hp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.contDiff_chartExtendHomeomorph, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothChartExtension.lean:45-52, lib 73afa41051ce.
theorem contDiff_chartExtendHomeomorph {e : OpenPartialHomeomorph E F} (he : IsSmoothChart e)
    (h : F ≃ₜ F) (hh : ContDiff ℝ ∞ h) {K : Set F}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (hfix : ∀ y, y ∉ K → h y = y) :
    ContDiff ℝ ∞ (chartExtendHomeomorph e h hK hKt hfix) := by
  have hc := contDiff_chartExtendFun (A := ℝ) he hK hKt
    (hh.comp contDiff_snd) (fun _ => homeomorph_mapsTo_of_fixed_compl h hKt hfix)
    (fun _ => hfix)
  exact hc.comp ((contDiff_const : ContDiff ℝ ∞ (fun _ : E => (0 : ℝ))).prodMk contDiff_id)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.contDiff_chartExtendHomeomorph_symm, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothChartExtension.lean:54-60, lib 73afa41051ce.
theorem contDiff_chartExtendHomeomorph_symm {e : OpenPartialHomeomorph E F} (he : IsSmoothChart e)
    (h : F ≃ₜ F) (hh : ContDiff ℝ ∞ h.symm) {K : Set F}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (hfix : ∀ y, y ∉ K → h y = y) :
    ContDiff ℝ ∞ (chartExtendHomeomorph e h hK hKt hfix).symm := by
  have hfixi : ∀ y, y ∉ K → h.symm y = y := fun y hy =>
    h.symm_apply_eq.mpr (hfix y hy).symm
  exact contDiff_chartExtendHomeomorph he h.symm hh hK hKt hfixi

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
