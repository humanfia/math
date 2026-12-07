import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.DiskSign
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SideSignAt

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z w : Disk}
namespace ImmersionChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.side_nonpos, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/BoundarySide.lean:17-61, lib 73afa41051ce.
theorem side_nonpos (C : ImmersionChart q ρ d z) (hq : Continuous q)
    (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (hzero : ∀ v : Disk, ρ (q (d v)) = 0 ↔ ‖(v : ℂ)‖ = 1)
    (hz : ‖(z : ℂ)‖ = 1) (hw : w ∈ C.U) (hwb : ‖(w : ℂ)‖ = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hinside : ∀ v : Disk, ‖(v : ℂ)‖ < 1 → s * ρ (q (d v)) < 0) :
    ∀ᶠ y in 𝓝 (d w), (C.φ (q y)).1.re ≤ 0 ↔ s * ρ (q y) ≤ 0 := by
  have hρw := (hzero w).mpr hwb
  have hlevel : ∀ x ∈ C.φ.source, ρ x = 0 ↔ (C.φ x).1.re = 0 := by
    intro x hx
    rw [← C.source] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (C.boundary hz y hy).2
  obtain ⟨σ, hσ, hsign⟩ := exists_side_sign_chart ⟨C.smooth, C.smooth_symm⟩ hρ
    (C.mem_source (C.mapsTo hw)) hρw (hreg _ hρw) hlevel
  have hsignY : ∀ᶠ y in 𝓝 (d w),
      (0 < ρ (q y) ↔ 0 < σ * (C.φ (q y)).1.re) ∧
      (ρ (q y) < 0 ↔ σ * (C.φ (q y)).1.re < 0) := hq.continuousAt.eventually hsign
  obtain ⟨N, hNsub, hN, hwN⟩ := mem_nhds_iff.mp hsignY
  obtain ⟨v, hv, hvi⟩ := exists_interior_mem_open
    (C.open_U.inter (hN.preimage d.continuous)) ⟨w, hw, hwN⟩
  have hside : (C.φ (q (d v))).1.re < 0 := by
    have h := C.boundary hz (d v) (C.mapsTo hv.1)
    apply lt_of_le_of_ne (h.1.mp ⟨v, hv.1, rfl⟩).2
    intro heq
    exact hvi.ne ((hzero v).mp (h.2.mpr heq))
  have hsgn := hNsub hv.2
  have hins := hinside v hvi
  have hσs : σ = s := by
    rcases hσ with hσ | hσ
    · have hn : ρ (q (d v)) < 0 := hsgn.2.mpr (by simpa [hσ] using hside)
      rcases hs with hs | hs
      · exact hσ.trans hs.symm
      · rw [hs] at hins
        nlinarith
    · have hp : 0 < ρ (q (d v)) := hsgn.1.mpr (by rw [hσ]; nlinarith)
      rcases hs with hs | hs
      · rw [hs] at hins
        nlinarith
      · exact hσ.trans hs.symm
  filter_upwards [hsignY] with y hy
  rw [hσs] at hy
  rcases hs with rfl | rfl
  · simpa only [one_mul, not_lt] using (not_congr hy.1).symm
  · simpa only [neg_one_mul, neg_lt_zero, not_lt, neg_nonpos] using (not_congr hy.2).symm

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z w : Disk}
namespace ImmersionChart
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {H : AmbientFamily A q ρ} {y₀ : Y}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.moving_side_nonpos, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/BoundarySide.lean:66-85, lib 73afa41051ce.
theorem moving_side_nonpos (C : ImmersionChart q ρ d z) (J : JointInverse H C.O y₀)
    (hq : Continuous q) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (hzero : ∀ v : Disk, ρ (q (d v)) = 0 ↔ ‖(v : ℂ)‖ = 1)
    (hz : ‖(z : ℂ)‖ = 1) (hw : w ∈ C.U) (hwb : ‖(w : ℂ)‖ = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hinside : ∀ v : Disk, ‖(v : ℂ)‖ < 1 → s * ρ (q (d v)) < 0)
    {a : A} (ha : (a, H.map a (d w)) ∈ J.domain) :
    ∀ᶠ y in 𝓝 (H.map a (d w)),
      (C.movingCoordinates J (a, q y)).1.re ≤ 0 ↔ s * ρ (q y) ≤ 0 := by
  have hi : Tendsto (H.map a).symm (𝓝 (H.map a (d w))) (𝓝 (d w)) := by
    simpa only [ContinuousAt, (H.map a).symm_apply_apply] using (H.map a).symm.continuous.continuousAt
      (x := H.map a (d w))
  have hc : Continuous (fun y : Y => (a, y)) := continuous_const.prodMk continuous_id
  filter_upwards [hi.eventually (C.side_nonpos hq hρ hreg hzero hz hw hwb hs hinside),
    hc.continuousAt.preimage_mem_nhds ((J.open_domain hq).mem_nhds ha)] with y hy hyd
  rw [C.movingCoordinates_actual J hyd]
  have hsign := H.nonpos_iff hq hρ.continuous s a ((H.map a).symm y)
  rw [(H.map a).apply_symm_apply] at hsign
  exact hy.trans hsign.symm

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
