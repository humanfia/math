import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.ParameterControl

open Complex Filter Topology Metric
namespace Submission.Obl.transit_gate_passage

/-- All channel constants can be made small by choosing the spatial radius once. -/
theorem exists_channel_radius {R η : ℝ} (hR : 0 < R) (hη : 0 < η) (L A E : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 12 ∧ 2 * r ≤ R ∧
      4 * L * r ≤ 1 / 16 ∧ 2 * A * (r + 4 * L * r ^ 2) ≤ 1 / 8 ∧
      E * (2 * r ^ 2) ≤ 1 / 4 ∧ 4 * E * r ≤ η := by
  have h₁ : ∀ᶠ r : ℝ in 𝓝 0, r < 1 / 12 := gt_mem_nhds (by norm_num)
  have h₂ : ∀ᶠ r : ℝ in 𝓝 0, 2 * r < R :=
    (show ContinuousAt (fun r : ℝ => 2 * r) 0 by fun_prop).eventually_lt continuousAt_const (by simpa)
  have h₃ : ∀ᶠ r : ℝ in 𝓝 0, 4 * L * r < 1 / 16 :=
    (show ContinuousAt (fun r : ℝ => 4 * L * r) 0 by fun_prop).eventually_lt continuousAt_const (by norm_num)
  have h₄ : ∀ᶠ r : ℝ in 𝓝 0, 2 * A * (r + 4 * L * r ^ 2) < 1 / 8 :=
    (show ContinuousAt (fun r : ℝ => 2 * A * (r + 4 * L * r ^ 2)) 0 by fun_prop).eventually_lt continuousAt_const (by norm_num)
  have h₅ : ∀ᶠ r : ℝ in 𝓝 0, E * (2 * r ^ 2) < 1 / 4 :=
    (show ContinuousAt (fun r : ℝ => E * (2 * r ^ 2)) 0 by fun_prop).eventually_lt continuousAt_const (by norm_num)
  have h₆ : ∀ᶠ r : ℝ in 𝓝 0, 4 * E * r < η :=
    (show ContinuousAt (fun r : ℝ => 4 * E * r) 0 by fun_prop).eventually_lt continuousAt_const (by simpa)
  have he := h₁.and (h₂.and (h₃.and (h₄.and (h₅.and h₆))))
  obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.mp he
  have hb := hdb (y := d / 2) (by simp only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < d / 2)]; linarith)
  exact ⟨d / 2, by positivity, hb.1.le, hb.2.1.le, hb.2.2.1.le, hb.2.2.2.1.le,
    hb.2.2.2.2.1.le, hb.2.2.2.2.2.le⟩

namespace PreparedFamily
variable {c z q : ℂ} {β : ℝ}

/-- Parameter bounds needed on the fixed small channel. -/
theorem small_parameters (p : PreparedFamily c z q β) (hq : q ≠ 0)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ a in 𝓝 c, p.height a ≤ r ∧ p.height a ≤ b ∧
      p.height a ^ 2 ≤ r / 12 ∧ |p.residue a| ≤ |β / 2| + 1 := by
  have h₁ := (p.height_cont hq).eventually_lt continuousAt_const (show p.height c < r by rwa [p.height_zero])
  have h₂ := (p.height_cont hq).eventually_lt continuousAt_const (show p.height c < b by rwa [p.height_zero])
  have h₃ := ((p.height_cont hq).pow 2).eventually_lt continuousAt_const
    (show p.height c ^ 2 < r / 12 by simpa only [p.height_zero, zero_pow (by decide : 2 ≠ 0)] using div_pos hr (by norm_num : (0 : ℝ) < 12))
  have h₄ := p.residue_cont.abs.eventually_lt continuousAt_const
    (show |p.residue c| < |β / 2| + 1 by rw [p.residue_zero']; linarith)
  filter_upwards [h₁, h₂, h₃, h₄] with a ha hb hc hd
  exact ⟨ha.le, hb.le, hc.le, hd.le⟩

end PreparedFamily
end Submission.Obl.transit_gate_passage
