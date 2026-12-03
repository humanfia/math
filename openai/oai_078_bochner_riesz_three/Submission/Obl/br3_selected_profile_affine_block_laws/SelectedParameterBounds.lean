/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedParameterBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedParameterBounds.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedScalarHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshParameterEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)

include hγ hγ1 hβ hm Hbase Hbelow

/-- The selected time-child exponent dominates the time profile's
increment over the original full physical parent. The same exponent
also controls original sampled surprises. -/
theorem time_parameter_exponent {u t : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hut : u ≤ t)
    (L : Fin 4 → ℝ) (hadm : matchedDepthAdmissible m L u) :
    ∃ a : ℝ,
      Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
        (A.limits.physicalAt u L)
        (fun l => scalarGridObservation (A.limits.precisionAt l) t (A.limits.timeAt l)) a ∧
      A.limits.time t - A.limits.time u ≤ a := by
  obtain ⟨a, H, hlim⟩ := A.scalar_prefix_homogeneity hm.le false u L hadm t
  refine ⟨a, H, ?_⟩
  exact A.path.time_parameter_lower_of_limit hγ hγ1 hβ hm Hbase Hbelow A.chart
    A.b A.b_lipschitz A.b_eq A.matched hu hut L hlim

/-- One fixed strict cap gap at aspect zero supplies positive normal
parameter growth for every original real parent and child query. -/
theorem normal_parameter_exponent {δ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    {u t : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hut : u < t) (ht : t < 1)
    (L : Fin 4 → ℝ) (hadm : matchedDepthAdmissible m L u) :
    ∃ a : ℝ,
      Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
        (A.limits.physicalAt u L)
        (fun l => scalarGridObservation (A.limits.precisionAt l) (m * t) (A.limits.normalAt l)) a ∧
      δ * (t - u) / 2 ≤ a := by
  obtain ⟨a, H, hlim⟩ := A.scalar_prefix_homogeneity hm.le true u L hadm (m * t)
  refine ⟨a, H, ?_⟩
  exact A.path.normal_parameter_lower_of_limit hγ hγ1 hβ hm Hbase Hbelow A.chart
    A.b A.b_lipschitz A.b_eq A.matched Hbetter hu hut ht L hlim

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
