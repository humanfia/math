/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshPhysicalPrefixGain.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshPhysicalPrefixGain.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshApertureObstacle

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel

namespace PhysicalProfile

theorem physicalAperturePoint_add_XY (b a u t : ℝ) :
    physicalAperturePoint b a u + t • Pi.single (0 : Fin 5) 1 +
      t • Pi.single (1 : Fin 5) 1 = physicalAperturePoint (b + t) a u := by
  rw [physicalAperturePoint_eq_vec, physicalAperturePoint_eq_vec]
  ext j
  fin_cases j <;> norm_num [Pi.single_apply, Matrix.vecHead, Matrix.vecTail,
    Pi.smul_apply, smul_eq_mul] <;> ring

theorem physicalAperturePoint_add_X_mem {m b a u t : ℝ}
    (hu : 0 ≤ u) (hdepth : a - b ≤ m * u) (ht : 0 ≤ t) :
    physicalAperturePoint b a u + t • Pi.single (0 : Fin 5) 1 ∈ matchedProfileDomain m := by
  rw [physicalAperturePoint_eq_vec]
  norm_num [matchedProfileDomain, matchedDepthAdmissible, depthTimeSplit, Pi.single_apply,
    Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul]
  exact ⟨hu, by linarith, by linarith, by linarith, by linarith⟩

end PhysicalProfile

namespace MeshPhysicalProfileLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : MeshPhysicalProfileLimits R)

/-- Contact and the internally derived full aperture obstacle force a
positive X-only increment on the ACTUAL four-coordinate physical profile.
The same proof keeps both middle data coordinates when m=1. -/
theorem prefix_gain_at_contact (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (b : ℝ → ℝ)
    (hrange : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m)
    (hcontact : ∀ u ∈ Ioo (0 : ℝ) 1,
      P.profile (PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u) + F.τ =
        2 * b u + (1 - γ) * m * u + 2 * R.time u - β * u) :
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → t ≤ m * u →
      γ * t ≤
        P.profile (PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u +
          t • Pi.single (0 : Fin 5) 1) -
        P.profile (PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u) := by
  intro u hu t ht htm
  obtain ⟨hb, htop⟩ := hrange u hu
  have hX := PhysicalProfile.physicalAperturePoint_add_X_mem (m := m) (b := b u)
    (a := b u + m * u) hu.1.le (by linarith) ht
  have hXY : PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u +
      t • Pi.single (0 : Fin 5) 1 + t • Pi.single (1 : Fin 5) 1 ∈
        PhysicalProfile.matchedProfileDomain m := by
    rw [PhysicalProfile.physicalAperturePoint_add_XY]
    exact PhysicalProfile.physicalAperturePoint_mem_domain hu.1.le (by linarith)
  have hY := P.profile_bounds.coordinate
    (PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u + t • Pi.single (0 : Fin 5) 1)
    (1 : Fin 5) t hX ht hXY
  rw [PhysicalProfile.physicalAperturePoint_add_XY] at hY
  norm_num [PhysicalProfile.matchedCoordinateCapacity, Fin.snoc] at hY
  have hobs := P.aperture_obstacle hγ hγ1 Hbase (b := b u + t) (a := b u + m * u)
    (by linarith) (by linarith) (by linarith) hu (by nlinarith only [htop])
  have hc := hcontact u hu
  dsimp only [apertureWeight] at hobs
  nlinarith only [hobs, hY.2, hc]

theorem exists_prefix_gain_at_contact (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) (b : ℝ → ℝ)
    (hrange : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m)
    (hcontact : ∀ u ∈ Ioo (0 : ℝ) 1,
      P.profile (PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u) + F.τ =
        2 * b u + (1 - γ) * m * u + 2 * R.time u - β * u) :
    ∀ u ∈ Ioo (0 : ℝ) 1, ∃ μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ μ →
      γ * t ≤
        P.profile (PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u +
          t • Pi.single (0 : Fin 5) 1) -
        P.profile (PhysicalProfile.physicalAperturePoint (b u) (b u + m * u) u) := by
  intro u hu
  exact ⟨m * u, mul_pos hm hu.1, P.prefix_gain_at_contact hγ hγ1 hm Hbase b hrange hcontact u hu⟩

end MeshPhysicalProfileLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
