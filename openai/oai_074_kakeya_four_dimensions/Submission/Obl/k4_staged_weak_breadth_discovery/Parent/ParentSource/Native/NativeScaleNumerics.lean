-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/ParentSource/Native/NativeScaleNumerics.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
/- Adapted from this LOT tree, o265, session x0943, commit 2677a0404c1ed53d6c31d9fee7cfe07a1745d292,
Submission/Obl/k4_staged_weak_breadth_discovery/Native/NativeScaleNumerics.lean.
All earlier source attributions below are retained. -/
-- Adapted from this LOT tree, o204/x0749, commit 6f2478eeecc213e54a9862f7bddfc3321aef9b01;
-- source Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/NativeScaleNumerics.lean. General numerical proofs are imported from accepted lib.

import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.Native.PaletteBudgetChoice
import Mathlib.Tactic.Linarith
import Submission.Lib.K4NativePreparationNumerics.NativeScaleNumerics

/-! General native preparation helpers imported from gate-accepted library g00875. -/

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.Native

export Submission.Lib.K4NativePreparationNumerics (
  native_palette_integer_bounds
  native_palette_inverse_floor
  native_angular_coefficient_envelope
  native_overlap_original_budget
  nativeEnvelopeConstant
  native_envelope_constants)

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.Native
