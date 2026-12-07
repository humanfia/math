import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.RadiusChoice
import Submission.Obl.transit_gate_passage.ModelChannel
import Submission.Obl.transit_gate_passage.ModelStep

open Complex Filter Topology Metric
open LeanEval.ComplexAnalysis
namespace Submission.Obl.transit_gate_passage

noncomputable def stepConstant (R : ℝ) : ℝ :=
  3 * ((3 + 2 * (2 * (2 / R ^ 2)) + 3 * (2 / R)) * 2 ^ 2)

theorem stepConstant_nonneg {R : ℝ} (hR : 0 < R) : 0 ≤ stepConstant R := by
  unfold stepConstant
  positivity

namespace PreparedFamily
variable {c z q : ℂ} {β : ℝ}

set_option maxHeartbeats 800000 in
/-- The prepared return map has a channel with all terminal points in the fixed outgoing tube. -/
theorem family_passageControl (p : PreparedFamily c z q β)
    {a w : ℂ} {R r L b H T η : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrsmall : r ≤ 1 / 12) (hrR : 2 * r ≤ R)
    (hL : 6 ≤ L) (hLr : 4 * L * r ≤ 1 / 16)
    (hnum : 2 * (|β / 2| + 1) * (r + 4 * L * r ^ 2) ≤ 1 / 8)
    (herror : stepConstant R * (2 * r ^ 2) ≤ 1 / 4)
    (hbudget : 4 * stepConstant R * r ≤ η) (hheight : H + η ≤ L / 2)
    (hb : 0 < b) (hbr : b ≤ r)
    (hparam : p.height a ≤ r ∧ p.height a ≤ b ∧
      p.height a ^ 2 ≤ r / 12 ∧ |p.residue a| ≤ |β / 2| + 1)
    (hQa : p.scale a ≠ 0) (ha : dist a c < p.radius)
    (hU : ∀ v ∈ closedBall (0 : ℂ) (4 * R),
      dist (p.unchart a v) z < p.radius ∧ DifferentiableAt ℂ (p.normalizedUnit a) v ∧
      p.normalizedUnit a v ≠ 0 ∧ ‖p.normalizedUnit a v‖ ≤ 2 ∧
      ‖(p.normalizedUnit a v)⁻¹‖ ≤ 2 ∧ ‖p.normalizedUnit a v - 1‖ ≤ 1 / 16)
    (hh : 0 < p.height a)
    (hs : p.chart a (p.s a) = Complex.I * (p.height a : ℂ))
    (ht : p.chart a (p.t a) = -Complex.I * (p.height a : ℂ))
    (hRs : (p.normalizedUnit a (Complex.I * (p.height a : ℂ)))⁻¹ =
      modelReciprocal (p.residue a) (Complex.I * (p.height a : ℂ)))
    (hRt : (p.normalizedUnit a (-Complex.I * (p.height a : ℂ)))⁻¹ =
      modelReciprocal (p.residue a) (-Complex.I * (p.height a : ℂ)))
    (hstart : -r ≤ (p.chart a w).re ∧ (p.chart a w).re ≤ r ∧
      |(p.chart a w).im| ≤ L * ((p.chart a w).re ^ 2 + p.height a ^ 2))
    (hstartHeight : |(p.coordinate a w).im| ≤ H)
    (hstartRe : (p.coordinate a w).re < T)
    (hupper : T + 4 + L < (modelCoordinate (p.residue a) (p.height a) (r / 2 : ℝ)).re)
    (hlower : (modelCoordinate (p.residue a) (p.height a) (b : ℂ)).re + L < T) :
    ∃ ctl : PassageControl ((Tantibar a)^[10]) (p.coordinate a) w T η,
      ∀ v ∈ ctl.channel, T ≤ (p.coordinate a v).re →
        p.chart a v ∈ terminalTube b r L := by
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hh2 : p.height a ^ 2 ≤ r ^ 2 := by nlinarith only [hh, hparam.1, hr]
  have hsize : 2 * L * (r + p.height a) ≤ 1 / 16 := by
    have hm := mul_le_mul_of_nonneg_left hparam.1 (by positivity : 0 ≤ 2 * L)
    nlinarith only [hm, hLr]
  have hnum' : 2 * |p.residue a| * (r + 2 * L * (r ^ 2 + p.height a ^ 2)) ≤ 1 / 8 := by
    apply le_trans _ hnum
    apply mul_le_mul (by linarith only [hparam.2.2.2]) _ (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hh2 (by positivity : 0 ≤ 2 * L)
    nlinarith only [hm]
  have hstep (v : ℂ) (hvl : -r ≤ v.re) (hvr : v.re ≤ r)
      (hvt : |v.im| ≤ L * (v.re ^ 2 + p.height a ^ 2)) :
      ‖p.chart a ((Tantibar a)^[10] (p.unchart a v)) - v -
        ((v.re ^ 2 + p.height a ^ 2 : ℝ) : ℂ)‖ ≤ (v.re ^ 2 + p.height a ^ 2) / 2 ∧
      ‖modelCoordinate (p.residue a) (p.height a) (p.chart a ((Tantibar a)^[10] (p.unchart a v))) -
        modelCoordinate (p.residue a) (p.height a) v - 1‖ ≤
        stepConstant R * (v.re ^ 2 + p.height a ^ 2) := by
    have hx : |v.re| ≤ r := abs_le.mpr ⟨hvl, hvr⟩
    have hx2 : v.re ^ 2 ≤ r ^ 2 := by nlinarith only [hvl, hvr]
    have hy : |v.im| ≤ 2 * L * r ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add hx2 hh2) hL0
      nlinarith only [hm, hvt]
    have hm := mul_le_mul_of_nonneg_right hLr hr.le
    have hn : ‖v‖ ≤ 2 * r := by
      have hn := Complex.norm_le_abs_re_add_abs_im v
      nlinarith only [hm, hy, hx, hn, hr]
    have hv : v ∈ closedBall (0 : ℂ) (4 * R) :=
      mem_closedBall_zero_iff.mpr (hn.trans (by linarith only [hrR, hR]))
    obtain ⟨hdom, hdiff, hnz, hnorm, hinv, hclose⟩ := hU v hv
    exact model_step_in_thin_tube (F := fun v => p.chart a ((Tantibar a)^[10] (p.unchart a v))) hh hR hr hrsmall hparam.1 hrR hL hsize hx hvt
      (fun x hx => (hU x hx).2.1.inv (hU x hx).2.2.1)
      (fun x hx => (hU x hx).2.2.2.2.1) hnz hnorm hclose hRs hRt
      (p.normalized_return hQa hs ht ha hdom)
  obtain ⟨ctl, hctl⟩ := model_passageControl hh hr hrsmall hparam.1 hL
    (stepConstant_nonneg hR) hsize hnum' herror (le_refl (-r)) (le_refl r) hr
    hparam.2.2.1 (by linarith only [hbudget] : 2 * stepConstant R * (r - -r) ≤ η)
    hheight hstart.1 hstart.2.1 hstart.2.2 hstartHeight hstartRe hupper hb.le hbr hlower hstep
  refine ⟨p.pullbackControl hQa ctl, ?_⟩
  intro v hv hT
  obtain ⟨_, hvr, hthin, hbr'⟩ := hctl (p.chart a v) hv
  have hbv := hbr' hT
  refine ⟨hbv, hvr, ?_⟩
  have hhv : p.height a ^ 2 ≤ (p.chart a v).re ^ 2 := by
    nlinarith only [hh, hparam.2.1, hbv, hb]
  have hm := mul_le_mul_of_nonneg_left hhv hL0
  nlinarith only [hthin, hm]

end PreparedFamily
end Submission.Obl.transit_gate_passage
