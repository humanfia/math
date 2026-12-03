import Submission.Obl.br3_selected_profile_affine_block_laws.MixedSelectedMeshProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshAnalyticData
import Submission.Obl.br3_selected_profile_affine_block_laws.ProfileData

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory Filter Set PhysicalProfile AnalyticCertificate
open Submission.Lib.BR3RateModel
open scoped Topology

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)

/-- The actual mixed selected mesh supplies all non-block fields of o210.
The same physical profile is used for contact, the obstacle and X gain. -/
noncomputable def profileData
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) : ProfileData γ β m := by
  let B := A.physical.ambient hm
  have hc := A.physical.contact A.path hγ hγ1 hβ hm Hbase A.chart
    A.b A.b_lipschitz A.b_eq A.matched A.range
  have hphys (u : ℝ) : physicalAperturePoint (A.b u) (A.b u + m * u) u =
      matchedAperturePoint m (A.b u) u := by
    ext j
    fin_cases j <;> norm_num [physicalAperturePoint, physicalApertureDepths,
      matchedAperturePoint, matchedApertureDepths, Fin.snoc] <;> ring
  have hcphys : ∀ u ∈ Ioo (0 : ℝ) 1,
      A.physical.profile (physicalAperturePoint (A.b u) (A.b u + m * u) u) + A.input.τ =
        2 * A.b u + (1 - γ) * m * u + 2 * A.limits.time u - β * u := by
    simpa only [hphys] using hc
  have hgain := A.physical.prefix_gain_at_contact hγ hγ1 hm Hbase A.b A.range hcphys
  refine {
    σ := B.σ
    K := B.K + A.bK + 1
    f := B.f
    b := A.b
    S := A.limits.time
    lip_f := B.lip.weaken
      ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le_one))
    lip_b := A.b_lipschitz.weaken
      ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le_one))
    lip_S := A.limits.time_lipschitz.weaken (le_add_of_nonneg_left zero_le)
    inc := B.inc
    mix := B.mix
    b_range := A.range
    derivative := A.derivative
    obstacle := ?_
    contact := ?_
    xgain := ?_ }
  · intro q hq hx htop
    rw [B.plane_eq]
    exact A.physical.obstacle hγ hγ1 Hbase hx hq (by nlinarith only [htop])
  · intro u hu
    rw [B.plane_eq]
    exact hc u hu
  · intro u hu
    refine ⟨m * u, mul_pos hm hu.1, ?_⟩
    intro t ht htu
    rw [B.X_eq]
    simpa only [hphys, incrementX] using hgain u hu t ht htu

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
