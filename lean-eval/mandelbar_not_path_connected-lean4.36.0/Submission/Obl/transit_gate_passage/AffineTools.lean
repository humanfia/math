import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.FamilyEndpoints
import Submission.Obl.transit_gate_passage.PassageControl

open Complex Filter Topology Metric
namespace Submission.Obl.transit_gate_passage

theorem baseline_inverse {q z : ℂ} (hq : q ≠ 0) (v : ℂ) :
    q * (z + v / q - z) = v := by field_simp; ring

theorem inverse_baseline {q z : ℂ} (hq : q ≠ 0) (w : ℂ) :
    z + q * (w - z) / q = w := by field_simp; ring

theorem compact_baseline_preimage {K : Set ℂ} (hK : IsCompact K) (q z : ℂ) :
    IsCompact ((fun v => z + v / q) '' K) := hK.image (by fun_prop)

namespace PreparedFamily
variable {c z q : ℂ} {β : ℝ}

theorem chart_unchart (p : PreparedFamily c z q β) {a : ℂ}
    (ha : p.scale a ≠ 0) (v : ℂ) : p.chart a (p.unchart a v) = v := by
  unfold chart unchart
  field_simp
  ring

theorem unchart_chart (p : PreparedFamily c z q β) {a : ℂ}
    (ha : p.scale a ≠ 0) (w : ℂ) : p.unchart a (p.chart a w) = w := by
  unfold chart unchart
  field_simp
  ring

/-- Pull a normalized channel back to the physical plane. -/
noncomputable def pullbackControl (p : PreparedFamily c z q β) {a w : ℂ} {F : ℂ → ℂ}
    {T budget : ℝ} (ha : p.scale a ≠ 0)
    (h : PassageControl (fun v => p.chart a (F (p.unchart a v)))
      (modelCoordinate (p.residue a) (p.height a)) (p.chart a w) T budget) :
    PassageControl F (p.coordinate a) w T budget where
  channel := p.chart a ⁻¹' h.channel
  position := fun v => h.position (p.chart a v)
  lower := h.lower
  upper := h.upper
  C := h.C
  C_nonneg := h.C_nonneg
  budget_bound := h.budget_bound
  start_mem := h.start_mem
  start_re := h.start_re
  position_lower := fun v hv => h.position_lower _ hv
  position_upper := fun v hv => h.position_upper _ hv
  step := by
    intro v hv ht
    have hs := h.step (p.chart a v) hv ht
    simpa only [p.unchart_chart ha, coordinate, Set.mem_preimage] using hs

end PreparedFamily
end Submission.Obl.transit_gate_passage
