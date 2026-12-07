-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LipschitzSwap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.LocallyLipschitzOperations

set_option maxSynthPendingDepth 3



open Filter Set
open scoped Topology

namespace LocallyLipschitzOn

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
  [PseudoEMetricSpace Z]

theorem comp_swap {s : Set X} {t : Set Y} {f : X × Y → Z}
    (hf : LocallyLipschitzOn (s ×ˢ t) f) :
    LocallyLipschitzOn (t ×ˢ s) (fun p : Y × X => f (p.2, p.1)) := by
  have hswap : LocallyLipschitzOn (t ×ˢ s) (Prod.swap : Y × X → X × Y) :=
    (LipschitzWith.prod_snd.prodMk LipschitzWith.prod_fst).locallyLipschitz.locallyLipschitzOn
  exact hf.comp hswap (fun _ hp => ⟨hp.2, hp.1⟩)

end LocallyLipschitzOn
