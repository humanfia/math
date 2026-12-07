import Submission.PTTransverseHomotopyCobordism
import Submission.MorseLedgerCobordism

/-!
# Spatial flatness of a transverse Pontryagin--Thom cobordism

`PTTransverseHomotopyData` already requires its sphere-valued homotopy to be
the south pole outside a spatial ball.  Its selected horizontal level map is
therefore literally the constant `-target` there.  The core PT file only uses
this fact to prove boundedness of the zero set; this file records the stronger
spatial-flatness statement needed by the separated-support configuration
calculus.

This is the safe compactification output available for a Cassini saddle after
passing through the transverse PT construction.  It does not assert that the
regular-value endpoint presentations are definitionally the original Cassini
endpoints; that endpoint comparison remains a separate obligation.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

open Set Function Metric
open scoped Topology RealInnerProductSpace

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

namespace PTTransverseHomotopyData

local notation "A" => EuclideanSpace ℝ (Fin (n + 1 + 1))
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- A radius one unit larger than the south-pole radius is nonnegative and
converts the strict exterior estimate in `exterior_south` to the weak estimate
used by `SpatialFlatOutside`. -/
theorem exists_nonneg_spatialFlatOutside
    (D : PTTransverseHomotopyData S₀ S₁) :
    ∃ R : ℝ, 0 ≤ R ∧
      D.toFramedLevelCobordism.SpatialFlatOutside (-D.target) 0 R := by
  obtain ⟨R, hR⟩ := D.exterior_south
  refine ⟨max R 0 + 1, by positivity, ?_⟩
  intro v hv
  have hnorm : R < ‖initCLM (n + 1) v‖ := by
    have hlarge : max R 0 + 1 ≤ ‖initCLM (n + 1) v‖ := by
      simpa [dist_zero_right] using hv
    have hstrict : R < max R 0 + 1 := by
      have hle : R ≤ max R 0 := le_max_left _ _
      linarith
    exact hstrict.trans_le hlarge
  have hsouth : D.sphere v = southPole n := hR v hnorm
  change D.levelMap v = -D.target
  rw [PTTransverseHomotopyData.levelMap]
  have hsouth' := congrArg Subtype.val hsouth
  rw [hsouth']
  change initCLM n (-eLast n) - D.target = -D.target
  rw [map_neg, initCLM_eLast, neg_zero, zero_sub]

/-- Signed and unsigned PT cobordisms have the same underlying spatial
flatness certificate. -/
theorem exists_nonneg_signedSpatialFlatOutside
    (D : PTTransverseHomotopyData S₀ S₁) :
    ∃ R : ℝ, 0 ≤ R ∧
      D.toSignedFramedLevelCobordism.SpatialFlatOutside (-D.target) 0 R := by
  obtain ⟨R, hR, hflat⟩ := D.exists_nonneg_spatialFlatOutside
  refine ⟨R, hR, ?_⟩
  change D.toFramedLevelCobordism.SpatialFlatOutside (-D.target) 0 R
  exact hflat

/-- The PT background is genuinely nonzero because the selected horizontal
value is required to be nonzero. -/
theorem neg_target_ne_zero (D : PTTransverseHomotopyData S₀ S₁) :
    -D.target ≠ 0 :=
  neg_ne_zero.mpr D.target_ne_zero

end PTTransverseHomotopyData

end Submission
