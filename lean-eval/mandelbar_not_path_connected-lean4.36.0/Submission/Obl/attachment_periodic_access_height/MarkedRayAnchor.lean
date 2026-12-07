import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.MarkedRayTrace50
import Submission.Obl.attachment_periodic_access_height.MarkedRayLanding

/-! The two characteristic rays land together at the marked parameter. -/

open Complex Set Filter Topology
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_41 : TraceRowInside traceDisks_41 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_42 : TraceRowInside traceDisks_42 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_43 : TraceRowInside traceDisks_43 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_44 : TraceRowInside traceDisks_44 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_45 : TraceRowInside traceDisks_45 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_46 : TraceRowInside traceDisks_46 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_47 : TraceRowInside traceDisks_47 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_48 : TraceRowInside traceDisks_48 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_49 : TraceRowInside traceDisks_49 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma traceInside_50 : TraceRowInside traceDisks_50 (markedExpansionFrames 0).disk (9 / 50000) := by
  decide +kernel

theorem marked_finite_ray_bound : MarkedFiniteRayBound := by
  intro n hn hm j u hu
  interval_cases n
  · have h := TraceRowInside.sound traceBounds_41 traceInside_41 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_42 traceInside_42 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_43 traceInside_43 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_44 traceInside_44 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_45 traceInside_45 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_46 traceInside_46 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_47 traceInside_47 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_48 traceInside_48 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_49 traceInside_49 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
  · have h := TraceRowInside.sound traceBounds_50 traceInside_50 j hu
    simpa only [markedRayCenter, Rat.cast_div, Rat.cast_ofNat] using h
/-- The marked component's characteristic portrait, certified directly
from the normalized external rays and finite rational disk estimates. -/
theorem marked_characteristic_common_landing : CharacteristicCommonLanding cW :=
  marked_common_landing_of_grid marked_finite_ray_bound

theorem marked_mem_characteristicSide : cW ∈ characteristicSide :=
  Or.inl ⟨cW_mem_mandelbar, marked_characteristic_common_landing⟩

end Submission.Obl.attachment_periodic_access_height
