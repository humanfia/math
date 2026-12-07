import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.BoundarySide
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingSheet

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d e : C(Disk, Y)} {S : FiniteNormalSystem q ρ d} {z w : Disk}
namespace MovingSheet
variable (M : MovingSheet S z) {a : S.Parameter} (he : ∀ v, e v = S.perturb a v) (ha : a ∈ M.V)
include he ha

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.eq_on, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingImages.lean:21-22, lib 73afa41051ce.
lemma eq_on {v : Disk} (hv : v ∈ M.C.U) : e v = M.H.map a (d v) :=
  (he v).trans (M.raw_eq a ha v hv)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.injective_on, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingImages.lean:24-27, lib 73afa41051ce.
lemma injective_on : InjOn e M.C.U := by
  intro v hv w hw h
  rw [M.eq_on he ha hv, M.eq_on he ha hw] at h
  exact M.C.inj_d hv hw ((M.H.map a).injective h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.image_eq, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingImages.lean:29-32, lib 73afa41051ce.
lemma image_eq : e '' M.C.U = (fun v => M.H.map a (d v)) '' M.C.U := by
  apply image_congr
  intro v hv
  exact M.eq_on he ha hv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.domain_germ, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingImages.lean:34-37, lib 73afa41051ce.
lemma domain_germ (hq : Continuous q) (hy : (a, e w) ∈ M.J.domain) :
    ∀ᶠ y in 𝓝 (e w), (a, y) ∈ M.J.domain :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    ((M.J.open_domain hq).mem_nhds hy)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.normal_eq_zero, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingImages.lean:39-46, lib 73afa41051ce.
lemma normal_eq_zero (hw : w ∈ M.C.U) (hy : (a, e w) ∈ M.J.domain) :
    M.normal (a, q (e w)) = 0 := by
  have him : e w ∈ (fun v => M.H.map a (d v)) '' M.C.U :=
    ⟨w, hw, (M.eq_on he ha hw).symm⟩
  have hzle : ‖(z : ℂ)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  rcases hzle.lt_or_eq with hz | hz
  · exact (M.C.movingCoordinates_interior M.J hz hy).mp him
  · exact ((M.C.movingCoordinates_boundary M.J hz hy).1.mp him).1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.interior_image_germ, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingImages.lean:48-76, lib 73afa41051ce.
lemma interior_image_germ (hq : Continuous q)
    (hzero : ∀ v : Disk, ρ (q (d v)) = 0 ↔ ‖(v : ℂ)‖ = 1)
    (hw : w ∈ M.C.U) (hwi : ‖(w : ℂ)‖ < 1) (hy : (a, e w) ∈ M.J.domain) :
    ∀ᶠ y in 𝓝 (e w), y ∈ e '' M.C.U ↔ M.normal (a, q y) = 0 := by
  have hzle : ‖(z : ℂ)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  rcases hzle.lt_or_eq with hz | hz
  · filter_upwards [M.domain_germ he ha hq hy] with y hyd
    rw [M.image_eq he ha]
    exact M.C.movingCoordinates_interior M.J hz hyd
  · have him : e w ∈ (fun v => M.H.map a (d v)) '' M.C.U :=
      ⟨w, hw, (M.eq_on he ha hw).symm⟩
    have hb := M.C.movingCoordinates_boundary M.J hz hy
    have hn : ρ (q (e w)) ≠ 0 := by
      rw [M.eq_on he ha hw]
      exact fun h => hwi.ne ((hzero w).mp ((M.H.level a (d w)).mp h))
    have hside : (M.C.movingCoordinates M.J (a, q (e w))).1.re < 0 :=
      lt_of_le_of_ne (hb.1.mp him).2 (fun h => hn (hb.2.mpr h))
    have hm : ContinuousAt (M.C.movingCoordinates M.J) (a, q (e w)) :=
      ((M.C.contDiffOn_movingCoordinates M.J).contDiffAt
        (M.J.e.open_target.mem_nhds hy.2)).continuousAt
    have harg : ContinuousAt (fun y : Y => (a, q y)) (e w) :=
      continuous_const.continuousAt.prodMk hq.continuousAt
    have hmc : ContinuousAt (fun y : Y => M.C.movingCoordinates M.J (a, q y)) (e w) :=
      hm.comp (f := fun y : Y => (a, q y)) harg
    have hc : ContinuousAt (fun y : Y => (M.C.movingCoordinates M.J (a, q y)).1.re) (e w) :=
      Complex.continuous_re.continuousAt.comp hmc.fst
    filter_upwards [M.domain_germ he ha hq hy, hc.eventually (gt_mem_nhds hside)] with y hyd hys
    rw [M.image_eq he ha, (M.C.movingCoordinates_boundary M.J hz hyd).1]
    exact and_iff_left (le_of_lt hys)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.boundary_image_germ, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingImages.lean:78-91, lib 73afa41051ce.
lemma boundary_image_germ (hq : Continuous q) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (hzero : ∀ v : Disk, ρ (q (d v)) = 0 ↔ ‖(v : ℂ)‖ = 1)
    (hz : ‖(z : ℂ)‖ = 1) (hw : w ∈ M.C.U) (hwb : ‖(w : ℂ)‖ = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hinside : ∀ v : Disk, ‖(v : ℂ)‖ < 1 → s * ρ (q (d v)) < 0)
    (hy : (a, e w) ∈ M.J.domain) :
    ∀ᶠ y in 𝓝 (e w), y ∈ e '' M.C.U ↔ M.normal (a, q y) = 0 ∧ s * ρ (q y) ≤ 0 := by
  have hy' : (a, M.H.map a (d w)) ∈ M.J.domain := by rwa [← M.eq_on he ha hw]
  have hsides := M.C.moving_side_nonpos M.J hq hρ hreg hzero hz hw hwb hs hinside hy'
  rw [← M.eq_on he ha hw] at hsides
  filter_upwards [M.domain_germ he ha hq hy, hsides] with y hyd hys
  rw [M.image_eq he ha, (M.C.movingCoordinates_boundary M.J hz hyd).1, hys]
  rfl

end MovingSheet
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
