/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshOriginalProcess.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshOriginalProcess.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshTimeEntropy
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalFrame
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalObservationAlphabet
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsDeficits

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable abbrev meshAt (l : ℕ) := S.mesh (R.shape.index l)

noncomputable abbrev precisionAt (l : ℕ) : ℝ := F.seq.ρ (S.index (R.shape.index l))

noncomputable abbrev particleAt (l : ℕ) (ω : (R.meshAt l).Ω) := ((R.meshAt l).source ω).1

noncomputable abbrev timeAt (l : ℕ) (ω : (R.meshAt l).Ω) : ℝ :=
  (F.seq.data (S.index (R.shape.index l))).c ((R.meshAt l).source ω).2

noncomputable abbrev normalAt (l : ℕ) := (R.meshAt l).originalSlope

noncomputable abbrev VAt (l : ℕ) := (F.seq.data (S.index (R.shape.index l))).V

noncomputable abbrev AAt (l : ℕ) := (F.seq.data (S.index (R.shape.index l))).A₀

noncomputable abbrev scalarBinAt (kind : Bool) (d : ℝ) (l : ℕ) (ω : (R.meshAt l).Ω) : ℤ :=
  scalarDepthBin (R.precisionAt l) d ((if kind then R.normalAt l else R.timeAt l) ω)

noncomputable abbrev physicalAt (u : ℝ) (L : Fin 4 → ℝ) (l : ℕ) :=
  PhysicalProfile.physicalGridObservation (R.precisionAt l) m u L
    (R.timeAt l) (R.normalAt l) (R.particleAt l) (R.VAt l) (R.AAt l)

theorem precisionAt_pos (l : ℕ) : 0 < R.precisionAt l := F.seq.precision_pos _

theorem precisionAt_lt_one (l : ℕ) : R.precisionAt l < 1 := F.seq.precision_lt_one _

theorem precisionAt_tendsto : Tendsto R.precisionAt atTop (𝓝 0) :=
  (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop

theorem time_scalar_tendsto (u : ℝ) :
    Tendsto (fun l => Obs.condEnt (R.meshAt l).p (R.scalarBinAt false u l) (R.particleAt l) /
      Real.log (1 / R.precisionAt l)) atTop (𝓝 (R.time u)) := by
  have hh := R.time_tendsto.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ u)
  apply hh.congr
  intro l
  exact (R.meshAt l).timeProfile_scalar u

/-- Original real-depth time increments have the difference of the
already selected time-profile limits, with the exact particle retained. -/
theorem time_prefix_increment_tendsto {u t : ℝ} (hut : u ≤ t) :
    Tendsto (fun l => Obs.condEnt (R.meshAt l).p (R.scalarBinAt false t l)
      (fun ω => (R.particleAt l ω, R.scalarBinAt false u l ω)) /
        Real.log (1 / R.precisionAt l)) atTop (𝓝 (R.time t - R.time u)) := by
  have hh := (R.time_scalar_tendsto t).sub (R.time_scalar_tendsto u)
  apply hh.congr
  intro l
  rw [← sub_div, obs_nested_conditional_increment]
  intro ω ω' h
  exact scalarDepthBin_nesting (R.precisionAt_pos l) (R.precisionAt_lt_one l).le hut h

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
