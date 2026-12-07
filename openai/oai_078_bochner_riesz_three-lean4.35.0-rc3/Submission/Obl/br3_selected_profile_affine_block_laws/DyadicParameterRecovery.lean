/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicParameterRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DyadicParameterRecovery.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/DyadicParameterRecovery.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarParameterPrefixes

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {d : ℕ}

/-- Several normalized parameter steps, including signed normal steps,
are recorded on ONE exact dyadic block clock. Their joint recording
recovers the corresponding original physical prefixes at bounded cost. -/
theorem dyadicParameters_prefix_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (decode : P → Fin d → ℤ) (raw : Ω → Fin d → ℝ)
    {ε h a : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (base fine sign : Fin d → ℝ)
    (hbase : ∀ j, 0 ≤ base j) (hf : ∀ j, base j + h ≤ fine j)
    (hsign : ∀ j, |sign j| = 1)
    (hdecode : ∀ ω j, decode (parent ω) j = scalarDepthBin ε (base j) (raw ω j)) :
    let parameter := finiteGridTag (fun ω j => scalarDepthBin (ε ^ h) a
      (scalarPrefixBlockParameter ε (base j) (fine j) (sign j) (raw ω j)))
    let physical := finiteGridTag (fun ω j => scalarDepthBin ε (base j + h * a) (sign j * raw ω j))
    conditional μ (fun ω => (parent ω, parameter ω)) (fun ω => (parent ω, physical ω)) ≤
        (d : ℝ) * Real.log 7 ∧
      conditional μ (fun ω => (parent ω, physical ω)) (fun ω => (parent ω, parameter ω)) ≤
        (d : ℝ) * Real.log 49 := by
  intro parameter physical
  let s := fun j => ((2 : ℝ) ^ parameterDepthLevel ε (base j + h * a))⁻¹
  let t := ((2 : ℝ) ^ parameterDepthLevel (ε ^ h) a)⁻¹
  let width := fun j => 4 * ε ^ base j
  let origin := fun p j => sign j * ((decode p j : ℝ) / (2 : ℝ) ^ parameterDepthLevel ε (base j))
  let x := fun ω j => sign j * raw ω j
  let y := fun ω j => scalarPrefixBlockParameter ε (base j) (fine j) (sign j) (raw ω j)
  have hρ : 0 < ε ^ h := Real.rpow_pos_of_pos hε _
  have hρ1 : ε ^ h ≤ 1 := Real.rpow_le_one hε.le hε1 hh
  have hparammesh := dyadic_width_bounds (d := a) hρ hρ1
  rw [max_eq_left ha.1, ← Real.rpow_mul hε.le] at hparammesh
  have herror (ω : Ω) (j : Fin d) :
      |y ω j - (x ω j - origin (parent ω) j) / width j| ≤ ((2 : ℕ) : ℝ) * t := by
    change |scalarPrefixBlockParameter ε (base j) (fine j) (sign j) (raw ω j) -
      (sign j * raw ω j - sign j * ((decode (parent ω) j : ℝ) /
        (2 : ℝ) ^ parameterDepthLevel ε (base j))) / width j| ≤ _
    rw [hdecode ω j]
    apply (scalarPrefixBlockParameter_error hε hε1 (hbase j) hh ha (hf j) (hsign j) (raw ω j)).trans
    change ε ^ (h * a) ≤ 2 * t
    have htlo : ε ^ (h * a) / 2 ≤ t := hparammesh.1
    linarith only [htlo]
  have hmeshes (j : Fin d) : s j ≤ width j * t ∧ width j * t ≤ 8 * s j := by
    have hp := Real.rpow_pos_of_pos hε (base j)
    have ht : 0 < t := inv_pos.mpr (pow_pos (by norm_num) _)
    have hphysical := dyadic_width_bounds (d := base j + h * a) hε hε1
    rw [max_eq_left (add_nonneg (hbase j) (mul_nonneg hh ha.1)), Real.rpow_add hε] at hphysical
    have hlo := mul_le_mul_of_nonneg_left hparammesh.1 hp.le
    have hhi := mul_le_mul_of_nonneg_left hparammesh.2 hp.le
    change ε ^ base j * (ε ^ (h * a) / 2) ≤ ε ^ base j * t at hlo
    change ε ^ base j * t ≤ ε ^ base j * ε ^ (h * a) at hhi
    change ε ^ base j * ε ^ (h * a) / 2 ≤ s j ∧ s j ≤ ε ^ base j * ε ^ (h * a) at hphysical
    change s j ≤ (4 * ε ^ base j) * t ∧ (4 * ε ^ base j) * t ≤ 8 * s j
    have hpt := mul_nonneg hp.le ht.le
    constructor <;> nlinarith only [hlo, hhi, hphysical.1, hphysical.2, hpt]
  have hr := affineGrid_recovery_entropy μ parent origin x y s (fun _ => t) width
    (fun _ => inv_pos.mpr (pow_pos (by norm_num) _))
    (fun _ => inv_pos.mpr (pow_pos (by norm_num) _))
    (fun j => by dsimp only [width]; positivity) 2 8 herror
    (fun j => (hmeshes j).1) (fun j => (hmeshes j).2)
  have hfgrid : (fun ω j => (⌊x ω j / s j⌋ : ℤ)) =
      (fun ω j => scalarDepthBin ε (base j + h * a) (sign j * raw ω j)) := by
    funext ω j
    simp only [x, s, scalarDepthBin, div_inv_eq_mul, mul_comm]
  have hggrid : (fun ω j => (⌊y ω j / t⌋ : ℤ)) =
      (fun ω j => scalarDepthBin (ε ^ h) a
        (scalarPrefixBlockParameter ε (base j) (fine j) (sign j) (raw ω j))) := by
    funext ω j
    simp only [y, t, scalarDepthBin, div_inv_eq_mul, mul_comm]
  dsimp only at hr
  rw [hfgrid, hggrid] at hr
  norm_num only [Nat.cast_ofNat] at hr
  exact hr

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
