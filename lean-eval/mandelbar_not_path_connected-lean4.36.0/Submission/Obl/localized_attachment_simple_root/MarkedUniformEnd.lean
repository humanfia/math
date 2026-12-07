import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.MarkedUniformRow11
open Complex Set Filter Topology
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.localized_attachment_simple_root

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma markedUniformInside : ParameterTraceInside markedUniformDisks_11 markedCycleDisks := by
  intro i
  fin_cases i <;> decide +kernel

theorem marked_uniform_landing_mem {c p : ℂ} (hc : c ∈ Mandelbar)
    (hcB : ‖c - cW‖ ≤ 1 / 100) (j : Fin 10)
    (hl : Tendsto (ray (bchart c) (traceNumerator j)) atBot (𝓝 p)) :
    ‖p - (markedCycleDisks j).center‖ ≤ ((markedCycleDisks j).radius : ℝ) := by
  have hcP : ‖c - markedParameterDisk.center‖ ≤ (markedParameterDisk.radius : ℝ) := by
    simpa [markedParameterDisk, RationalRayDisk.center, cW] using hcB
  exact cycle_sphere_landing_mem hc (marked_cycle_sphere_separated hcB)
    (div_pos (parameterGridTime_pos 0) (by positivity))
    (ParameterTraceInside.sound (markedUniformBounds_11 hc hcP) markedUniformInside) j hl

end Submission.Obl.localized_attachment_simple_root
