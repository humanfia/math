-- Integrated from this LOT tree, o005/x0093, commit 2687b799f5f9,
-- WeightedChart/OriginalPencilCertificates.lean; original attribution follows.
-- The common-count and logarithmic conversion steps adapt this LOT tree,
-- o209/x0826, PencilProfiles.lean, branch x0826 at 3df6fd32.
import Submission.Obl.br3_ren_wang.Supercritical.OriginalPencilPrefixes
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)

/-- The actual occupied pencil counts are common to every source point. -/
theorem original_pencil_prefix_card_eq {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (src : Supercritical.RegularSource ρ η s d N n P m T) {j : ℕ} (hj : j ≤ n)
    {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) :
    ((T x).image (blockGrid N j)).card = ((T y).image (blockGrid N j)).card :=
  Submission.Obl.br3_rw_sharp_joint_reverse_pruning.fibre_image_card_eq src.cfg.2.2.2.2.1
    (fun z hz => (src.cfg.2.2.2.2.2 z hz).1) (src.pencil_regular j hj) hx hy

-- Generalized from this LOT tree, o209/x0826, PencilProfiles.lean,
-- prefix_certificate_iff_log_profile (branch x0826 at 3df6fd32).
-- The present statement also retains an arbitrary conditional pencil root.
/-- An actual conditional pencil certificate is exactly its logarithmic
profile lower bound, with the same original power allowance. -/
theorem pencil_window_certificate_iff_log_profile {N : ℕ} (hN : 0 < N)
    {ρ η β : ℝ} (hρ : 0 < ρ) (S : Finset Plane) (hS : S.Nonempty) (a b : ℕ) :
    (((S.image (blockGrid N a)).card : ℝ) ≤
      ρ ^ (-η) * (mesh N (b - a)) ^ β * (S.image (blockGrid N b)).card) ↔
    β * (b - a : ℕ) ≤ gridLogProfile N S b - gridLogProfile N S a +
      η * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) := by
  have hB : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hF (j : ℕ) : (0 : ℝ) < (S.image (blockGrid N j)).card :=
    Nat.cast_pos.mpr (hS.image _).card_pos
  have hpρ := Real.rpow_pos_of_pos hρ (-η)
  have hpm := Real.rpow_pos_of_pos (mesh_pos N (b - a)) β
  have hpos := mul_pos (mul_pos hpρ hpm) (hF b)
  rw [← Real.log_le_log_iff (hF a) hpos]
  rw [Real.log_mul (mul_pos hpρ hpm).ne' (hF b).ne',
    Real.log_mul hpρ.ne' hpm.ne', Real.log_rpow hρ,
    Real.log_rpow (mesh_pos N (b - a)), log_mesh]
  unfold gridLogProfile
  rw [← sub_div, ← add_div, le_div_iff₀ hB]
  rw [one_div, Real.log_inv]
  constructor <;> intro hh <;> nlinarith only [hh]

/-- Before a resolved original horizon, additive block-profile error
fits the same original logarithmic allowance. -/
theorem original_profile_slack_le {N qL : ℕ} (hN : 0 < N)
    {ρ ψ ζ : ℝ} (hρ : 0 < ρ) (hρq : ρ ≤ mesh N qL)
    (hζ : 0 ≤ ζ) (hψ : ψ ≤ ζ) :
    ψ * qL ≤ ζ * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) := by
  have hB : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hclock : ((N : ℝ) * Real.log 2) * qL ≤ Real.log (1 / ρ) := by
    have hh := Real.log_le_log hρ hρq
    rw [log_mesh] at hh
    rw [one_div, Real.log_inv]
    nlinarith only [hh]
  have hψq := mul_le_mul_of_nonneg_right hψ (Nat.cast_nonneg qL)
  have hψB := mul_le_mul_of_nonneg_right hψq hB.le
  have hζB := mul_le_mul_of_nonneg_left hclock hζ
  apply (le_div_iff₀ hB).mpr
  nlinarith only [hψB, hζB]

/-- A conditional finite pencil inequality at one actual source point
certifies every original pencil. Its additive error is paid once by the
resolved original horizon, independent of the two pencil endpoints. -/
theorem original_pencil_certificate_of_profile_slack
    {ρ η s d β ψ ζ : ℝ} {N n qL a b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (src : Supercritical.RegularSource ρ η s d N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) (hρq : ρ ≤ mesh N qL)
    (hqn : qL ≤ n) (ha : a ≤ qL) (hb : b ≤ qL) (hζ : 0 ≤ ζ) (hψ : ψ ≤ ζ)
    {x₀ : Plane} (hx₀ : x₀ ∈ P)
    (hlower : β * (b - a : ℕ) ≤ gridLogProfile N (T x₀) b -
      gridLogProfile N (T x₀) a + ψ * qL) :
    ∀ x ∈ P, (((T x).image (blockGrid N a)).card : ℝ) ≤
      ρ ^ (-ζ) * (mesh N (b - a)) ^ β * ((T x).image (blockGrid N b)).card := by
  have hT : (T x₀).Nonempty := card_pos.mp (by
    rw [(src.cfg.2.2.2.2.2 x₀ hx₀).1]
    exact src.cfg.2.2.2.2.1)
  have hallow := original_profile_slack_le hN hρ hρq hζ hψ
  intro x hx
  rw [original_pencil_prefix_card_eq src (ha.trans hqn) hx hx₀,
    original_pencil_prefix_card_eq src (hb.trans hqn) hx hx₀]
  apply (pencil_window_certificate_iff_log_profile hN hρ (T x₀) hT a b).mpr
  linarith only [hlower, hallow]

end Submission.Obl.br3_ren_wang.WeightedChart
