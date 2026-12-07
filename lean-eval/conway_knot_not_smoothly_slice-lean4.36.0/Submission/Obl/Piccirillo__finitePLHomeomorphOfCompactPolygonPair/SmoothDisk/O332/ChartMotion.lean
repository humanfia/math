import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ChartExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ProjectionChart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothChartExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z : Disk}
namespace ImmersionChart
variable (C : ImmersionChart q ρ d z) (hq : IsLocalHomeomorph q) (H : ℝ → (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKt : K ⊆ C.φ.target) (hfix : ∀ t v, v ∉ K → H t v = v)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:21-23, lib 73afa41051ce.
/-- Lift the supported coordinate homeomorphism to `Y`, extending by identity. -/
def liftMotion (t : ℝ) : Y ≃ₜ Y :=
  chartExtendHomeomorph (C.ambientChart hq) (H t) hK hKt (hfix t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion_map_source, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:25-28, lib 73afa41051ce.
lemma liftMotion_map_source (t : ℝ) {x : Y} (hx : x ∈ C.O) :
    C.liftMotion hq H hK hKt hfix t x ∈ C.O :=
  chartExtendFun_map_source (e := C.ambientChart hq)
    (homeomorph_mapsTo_of_fixed_compl (e := C.ambientChart hq) (H t) hKt (hfix t)) hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion_coordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:30-33, lib 73afa41051ce.
lemma liftMotion_coordinates (t : ℝ) {x : Y} (hx : x ∈ C.O) :
    C.φ (q (C.liftMotion hq H hK hKt hfix t x)) = H t (C.φ (q x)) :=
  chartExtendFun_apply_chart (e := C.ambientChart hq)
    (homeomorph_mapsTo_of_fixed_compl (e := C.ambientChart hq) (H t) hKt (hfix t)) hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion_q, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:35-40, lib 73afa41051ce.
lemma liftMotion_q (t : ℝ) {x : Y} (hx : x ∈ C.O) :
    q (C.liftMotion hq H hK hKt hfix t x) = chartExtendFun C.φ (H t) (q x) := by
  change q (chartExtendFun (C.ambientChart hq) (H t) x) = _
  rw [chartExtendFun_of_mem hx, chartExtendFun_of_mem (C.mem_source hx)]
  exact C.ambientChart_symm_coordinates hq
    (homeomorph_mapsTo_of_fixed_compl (H t) hKt (hfix t) (C.φ.map_source (C.mem_source hx)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion_fixed, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:42-44, lib 73afa41051ce.
lemma liftMotion_fixed (t : ℝ) {x : Y} (hx : x ∉ (C.ambientChart hq).symm '' K) :
    C.liftMotion hq H hK hKt hfix t x = x :=
  chartExtendFun_eq_self_of_not_mem_support (hfix t) hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion_zero, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:46-51, lib 73afa41051ce.
lemma liftMotion_zero (hH0 : ∀ v, H 0 v = v) (x : Y) :
    C.liftMotion hq H hK hKt hfix 0 x = x := by
  change chartExtendFun (C.ambientChart hq) (H 0) x = x
  by_cases hx : x ∈ (C.ambientChart hq).source
  · rw [chartExtendFun_of_mem hx, hH0, (C.ambientChart hq).left_inv hx]
  · exact chartExtendFun_of_not_mem hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.continuous_liftMotion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:53-57, lib 73afa41051ce.
lemma continuous_liftMotion
    (hc : Continuous (fun p : ℝ × (ℂ × ℝ) => H p.1 p.2)) :
    Continuous (fun p : ℝ × Y => C.liftMotion hq H hK hKt hfix p.1 p.2) :=
  continuous_chartExtendFun (e := C.ambientChart hq) hK hKt hc
    (fun t => homeomorph_mapsTo_of_fixed_compl (e := C.ambientChart hq) (H t) hKt (hfix t)) hfix

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.smoothOver_liftMotion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:59-78, lib 73afa41051ce.
lemma smoothOver_liftMotion (hs : ∀ t, ContDiff ℝ ∞ (H t) ∧ ContDiff ℝ ∞ (H t).symm)
    (t : ℝ) : SmoothOver q (C.liftMotion hq H hK hKt hfix t) := by
  intro x
  have hφ : IsSmoothChart C.φ := ⟨C.smooth, C.smooth_symm⟩
  by_cases hx : x ∈ C.O
  · let F := chartExtendHomeomorph C.φ (H t) hK hKt (hfix t)
    have hFs : ContDiff ℝ ∞ F := contDiff_chartExtendHomeomorph hφ (H t) (hs t).1 hK hKt (hfix t)
    have hFi : ContDiff ℝ ∞ F.symm :=
      contDiff_chartExtendHomeomorph_symm hφ (H t) (hs t).2 hK hKt (hfix t)
    refine ⟨F.toOpenPartialHomeomorph, IsSmoothChart.of_homeomorph F hFs hFi, trivial, ?_⟩
    filter_upwards [C.open_O.mem_nhds hx] with y hy
    exact C.liftMotion_q hq H hK hKt hfix t hy
  · have hC : IsClosed ((C.ambientChart hq).symm '' K) :=
      (hK.image_of_continuousOn ((C.ambientChart hq).continuousOn_symm.mono hKt)).isClosed
    have hn : x ∉ (C.ambientChart hq).symm '' K := by
      rintro ⟨v, hv, hvx⟩
      exact hx (hvx ▸ (C.ambientChart hq).map_target (hKt hv))
    refine ⟨OpenPartialHomeomorph.refl E, IsSmoothChart.refl, trivial, ?_⟩
    filter_upwards [hC.isOpen_compl.mem_nhds hn] with y hy
    exact congrArg q (C.liftMotion_fixed hq H hK hKt hfix t hy)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.smoothFamily_liftMotion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:80-98, lib 73afa41051ce.
lemma smoothFamily_liftMotion
    (hs : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ) => H p.1 p.2)) :
    SmoothFamilyOver q (fun t x => C.liftMotion hq H hK hKt hfix t x) := by
  intro t x
  by_cases hx : x ∈ C.O
  · let F : ℝ × E → E := fun p => chartExtendFun C.φ (H p.1) p.2
    have hFs : ContDiff ℝ ∞ F := contDiff_chartExtendFun ⟨C.smooth, C.smooth_symm⟩ hK hKt hs
      (fun t => homeomorph_mapsTo_of_fixed_compl (H t) hKt (hfix t)) hfix
    refine ⟨F, hFs.contDiffAt, ?_⟩
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (C.open_O.mem_nhds hx)] with p hp
    exact C.liftMotion_q hq H hK hKt hfix p.1 hp
  · have hC : IsClosed ((C.ambientChart hq).symm '' K) :=
      (hK.image_of_continuousOn ((C.ambientChart hq).continuousOn_symm.mono hKt)).isClosed
    have hn : x ∉ (C.ambientChart hq).symm '' K := by
      rintro ⟨v, hv, hvx⟩
      exact hx (hvx ▸ (C.ambientChart hq).map_target (hKt hv))
    refine ⟨Prod.snd, contDiff_snd.contDiffAt, ?_⟩
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hn)] with p hp
    exact congrArg q (C.liftMotion_fixed hq H hK hKt hfix p.1 hp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion_level_boundary, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:100-107, lib 73afa41051ce.
lemma liftMotion_level_boundary (hz : ‖(z : ℂ)‖ = 1)
    (hfirst : ∀ t v, (H t v).1 = v.1) (t : ℝ) (x : Y) :
    ρ (q (C.liftMotion hq H hK hKt hfix t x)) = 0 ↔ ρ (q x) = 0 := by
  by_cases hx : x ∈ C.O
  · rw [(C.boundary hz _ (C.liftMotion_map_source hq H hK hKt hfix t hx)).2,
      C.liftMotion_coordinates hq H hK hKt hfix t hx, hfirst, (C.boundary hz x hx).2]
  · change ρ (q (chartExtendFun (C.ambientChart hq) (H t) x)) = 0 ↔ _
    rw [chartExtendFun_of_not_mem hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.liftMotion_level_interior, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartMotion.lean:109-114, lib 73afa41051ce.
lemma liftMotion_level_interior (hρ : ∀ x ∈ C.O, ρ (q x) ≠ 0) (t : ℝ) (x : Y) :
    ρ (q (C.liftMotion hq H hK hKt hfix t x)) = 0 ↔ ρ (q x) = 0 := by
  by_cases hx : x ∈ C.O
  · exact iff_of_false (hρ _ (C.liftMotion_map_source hq H hK hKt hfix t hx)) (hρ x hx)
  · change ρ (q (chartExtendFun (C.ambientChart hq) (H t) x)) = 0 ↔ _
    rw [chartExtendFun_of_not_mem hx]

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
