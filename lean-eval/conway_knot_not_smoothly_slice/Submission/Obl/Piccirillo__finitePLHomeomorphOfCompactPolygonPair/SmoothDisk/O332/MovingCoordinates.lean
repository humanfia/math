import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z : Disk} {H : AmbientFamily A q ρ} {y₀ : Y}
namespace ImmersionChart
variable (C : ImmersionChart q ρ d z) (J : JointInverse H C.O y₀)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingCoordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:18-18, lib 73afa41051ce.
def movingCoordinates (p : A × E) : ℂ × ℝ := C.φ (J.e.symm p).2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.contDiffOn_movingCoordinates, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:20-21, lib 73afa41051ce.
lemma contDiffOn_movingCoordinates : ContDiffOn ℝ ∞ (C.movingCoordinates J) J.e.target :=
  C.smooth.comp J.smooth_symm.snd (fun p hp => C.source ▸ J.inverse_source p hp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingCoordinates_actual, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:23-25, lib 73afa41051ce.
lemma movingCoordinates_actual {a : A} {y : Y} (hp : (a, y) ∈ J.domain) :
    C.movingCoordinates J (a, q y) = C.φ (q ((H.map a).symm y)) :=
  congrArg C.φ (J.actual_inverse_of_mem hp).1.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingCoordinates_zero, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:27-30, lib 73afa41051ce.
lemma movingCoordinates_zero {x : E} (hx : (0, x) ∈ J.e.target) :
    C.movingCoordinates J (0, x) = C.φ x := by
  unfold movingCoordinates
  rw [J.zero_symm x hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingCoordinates_zero_germ, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:32-36, lib 73afa41051ce.
lemma movingCoordinates_zero_germ :
    (fun x => C.movingCoordinates J (0, x)) =ᶠ[𝓝 (q y₀)] C.φ := by
  have hc : Continuous (fun x : E => ((0 : A), x)) := continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds (J.e.open_target.mem_nhds J.mem_target)] with x hx
  exact C.movingCoordinates_zero J hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingCoordinates_transport, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:38-45, lib 73afa41051ce.
lemma movingCoordinates_transport (hq : Continuous q) :
    ∀ᶠ p : A × Y in 𝓝 (0, y₀),
      C.movingCoordinates J (p.1, q (H.map p.1 p.2)) = C.φ (q p.2) := by
  have hc : Continuous (fun p : A × Y => (p.1, H.map p.1 p.2)) :=
    continuous_fst.prodMk H.continuous
  have hbase : ((0 : A), H.map 0 y₀) ∈ J.domain := by rw [H.zero]; exact J.mem_domain
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((J.open_domain hq).mem_nhds hbase)] with p hp
  rw [C.movingCoordinates_actual J hp, (H.map p.1).symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.image_moved_iff, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:47-53, lib 73afa41051ce.
private lemma image_moved_iff (a : A) (y : Y) :
    y ∈ (fun v => H.map a (d v)) '' C.U ↔ (H.map a).symm y ∈ d '' C.U := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (H.map a).symm_apply_apply (d v) |>.symm⟩
  · rintro ⟨v, hv, hvy⟩
    exact ⟨v, hv, (congrArg (H.map a) hvy).trans ((H.map a).apply_symm_apply y)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingCoordinates_interior, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:55-59, lib 73afa41051ce.
lemma movingCoordinates_interior (hz : ‖(z : ℂ)‖ < 1) {a : A} {y : Y}
    (hp : (a, y) ∈ J.domain) :
    y ∈ (fun v => H.map a (d v)) '' C.U ↔ (C.movingCoordinates J (a, q y)).2 = 0 := by
  rw [C.movingCoordinates_actual J hp, C.image_moved_iff a y]
  exact C.interior hz _ (J.actual_inverse_of_mem hp).2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.movingCoordinates_boundary, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingCoordinates.lean:61-71, lib 73afa41051ce.
lemma movingCoordinates_boundary (hz : ‖(z : ℂ)‖ = 1) {a : A} {y : Y}
    (hp : (a, y) ∈ J.domain) :
    (y ∈ (fun v => H.map a (d v)) '' C.U ↔
      (C.movingCoordinates J (a, q y)).2 = 0 ∧ (C.movingCoordinates J (a, q y)).1.re ≤ 0) ∧
      (ρ (q y) = 0 ↔ (C.movingCoordinates J (a, q y)).1.re = 0) := by
  rw [C.movingCoordinates_actual J hp, C.image_moved_iff a y]
  have hb := C.boundary hz _ (J.actual_inverse_of_mem hp).2
  refine ⟨hb.1, ?_⟩
  have hl := H.level a ((H.map a).symm y)
  rw [(H.map a).apply_symm_apply] at hl
  exact hl.trans hb.2

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
