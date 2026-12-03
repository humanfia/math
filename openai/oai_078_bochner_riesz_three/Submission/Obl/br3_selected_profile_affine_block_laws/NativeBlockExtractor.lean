import Submission.Obl.br3_selected_profile_affine_block_laws.NativeBlockTests
import Submission.Obl.br3_selected_profile_affine_block_laws.BlockInterface

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- The finite-codebook extraction interface. All tests and both
information budgets concern one original selected mesh law. -/
def NativeBlockExtractor {γ β m : ℝ} (M : MixedSelectedMeshProfile γ β m) : Prop :=
  ∀ (hm : 0 < m) (n N : ℕ) (r : Fin 4 → Fin n) (A : Fin n → ℝ)
    {i v w h s σ η κ : ℝ},
    0 < n → n ≤ 4 → (∀ j, 0 ≤ A j ∧ A j ≤ 4) →
    (0 ≤ s ∧ s ≤ 1) → (0 ≤ σ ∧ σ ≤ 1) →
    0 < N → 1 / (N : ℝ) ≤ η → 0 < η → η ≤ 1 → 16 * η ≤ κ →
    0 ≤ i → v ∈ Ioo (0 : ℝ) 1 → v ≤ w → w < 1 → 0 < h →
    h ≤ w - v → h ≤ m * (w - v) →
    NativeBlockTests M n N r A i v w h s σ η →
    (∀ᶠ l in atTop, M.limits.originalBlockPairInformation i v w h l +
      clockGroupMultiInformation (M.limits.meshAt l).p (M.limits.blockParentAt i v w l) r
        ((M.limits.precisionAt l) ^ h) (M.limits.blockDataAt i v w h l) ≤
          (η / 64) * Real.log (1 / (M.limits.precisionAt l) ^ h)) →
    ∀ᶠ l in atTop, FiniteAffineBlockLaw n r A s σ ((M.limits.precisionAt l) ^ h) κ

end Submission.Obl.br3_selected_profile_affine_block_laws
