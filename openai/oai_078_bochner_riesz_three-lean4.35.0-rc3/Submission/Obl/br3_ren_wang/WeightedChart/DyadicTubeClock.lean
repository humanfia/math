import Submission.Obl.br3_ren_wang.WeightedChart.PhysicalParent
import Submission.Obl.br3_ren_wang.WeightedChart.PrefixRecovery
import Submission.Obl.br3_ren_wang.WeightedChart.PencilScaleMatch
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.PrefixTransfer

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (IΩ cLab)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono mesh_window_factor)
open SupercriticalChart.Chart (twidth twidth_pos)

/-- The original dyadic terminal determines the actual chart mesh. -/
noncomputable def tubeClockScale (N a₀ k qL : ℕ) : ℝ := mesh N (qL - (a₀ + k))

/-- The physical width and the actual native chart scale multiply to
the ORIGINAL terminal point mesh, with no comparison constant. -/
theorem tubeClockScale_factor {N a₀ k qL : ℕ} (hfit : a₀ + k ≤ qL) :
    twidth N a₀ k * tubeClockScale N a₀ k qL = mesh N qL := by
  have hsum : mesh N (a₀ + k) = mesh N a₀ * mesh N k := by
    rw [mesh_window_factor N a₀ (a₀ + k) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  change (mesh N k * mesh N a₀) * mesh N (qL - (a₀ + k)) = mesh N qL
  rw [mesh_window_factor N (a₀ + k) qL hfit, hsum]
  ring

/-- On all resolved native prefixes the actual physical parent is
UNCLIPPED. Only one ORIGINAL block of integer division is lost. -/
theorem tubeClockScale_parent {N a₀ k qL J j : ℕ} (hN : 0 < N)
    (hfit : a₀ + k ≤ qL) (hmesh : tubeClockScale N a₀ k qL ≤ mesh J j) :
    chartParentLevel N a₀ k qL J j = a₀ + J * j / N ∧
      N * chartParentLevel N a₀ k qL J j ≤ N * a₀ + J * j ∧
      N * a₀ + J * j < N * chartParentLevel N a₀ k qL J j + N := by
  have hbits : J * j ≤ N * (qL - (a₀ + k)) :=
    Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.bit_depth_le_of_mesh_le hmesh
  have hdiv : J * j / N ≤ qL - (a₀ + k) := by
    calc
      _ ≤ (N * (qL - (a₀ + k))) / N := Nat.div_le_div_right hbits
      _ = _ := Nat.mul_div_cancel_left _ hN
  have hparent : chartParentLevel N a₀ k qL J j = a₀ + J * j / N :=
    min_eq_left (by omega)
  refine ⟨hparent, ?_⟩
  rw [hparent, Nat.mul_add]
  have hm := Nat.mod_lt (J * j) hN
  have hd := Nat.mod_add_div (J * j) N
  constructor <;> omega

/-- The terminal point-prefix recovery has B=1 at this clock, hence a
single absolute entropy constant independent of BOTH block lengths. -/
theorem tubeClockScale_recovery_fit {N a₀ k qL J t : ℕ}
    (hfit : a₀ + k ≤ qL) (hmesh : tubeClockScale N a₀ k qL ≤ mesh J t) :
    mesh N qL ≤ (1 : ℝ) * twidth N a₀ k * mesh J t := by
  rw [one_mul, ← tubeClockScale_factor hfit]
  exact mul_le_mul_of_nonneg_left hmesh (twidth_pos N a₀ k).le

/-- The same fit used to recover the original terminal prefix ensures
that every native angular parent lies before that terminal. Fine pencil
certificates are needed only on the actual shortened point window. -/
theorem pencil_parent_le_original_terminal {N a₀ k qL J t j : ℕ}
    (hN : 0 < N) (hfit : a₀ + k ≤ qL) (hj : j ≤ t)
    (hgrid : mesh N qL ≤ twidth N a₀ k * mesh J t) :
    a₀ + pencilParentLevel N k J j ≤ qL := by
  have hσt : tubeClockScale N a₀ k qL ≤ mesh J t := by
    have hh : twidth N a₀ k * tubeClockScale N a₀ k qL ≤
        twidth N a₀ k * mesh J t := by
      rw [tubeClockScale_factor hfit]
      exact hgrid
    exact le_of_mul_le_mul_left hh (twidth_pos N a₀ k)
  have hpar := (tubeClockScale_parent hN hfit (hσt.trans (mesh_mono J hj))).1
  have hbound := (chartParentLevel_bounds N a₀ k qL J j hfit).2.1
  rw [hpar] at hbound
  have hdiv : (J * j - 2) / N ≤ J * j / N := Nat.div_le_div_right (Nat.sub_le _ _)
  unfold pencilParentLevel
  omega

/-- Three native blocks leave the eightfold chart incidence scale
resolved, including the cases where fewer than three blocks exist. -/
theorem native_reserved_endpoint_resolved {J v : ℕ} {σ : ℝ}
    (hJ : 0 < J) (hδ : 8 * σ ≤ 1) (hprev : 2 * σ < mesh J (v - 1)) :
    8 * σ ≤ mesh J (v - 3) := by
  by_cases hv : 3 ≤ v
  · have hsmall : 4 * mesh J 2 ≤ (1 : ℝ) := by
      unfold mesh
      rw [mul_one_div]
      apply (div_le_one (by positivity)).mpr
      have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ J * 2 by omega)
      norm_num only [pow_two] at hh
      exact hh
    have hgap : (v - 1) - (v - 3) = 2 := by omega
    have hfactor : 4 * mesh J (v - 1) ≤ mesh J (v - 3) := by
      rw [mesh_window_factor J (v - 3) (v - 1) (by omega), hgap]
      calc
        _ = mesh J (v - 3) * (4 * mesh J 2) := by ring
        _ ≤ mesh J (v - 3) * 1 := mul_le_mul_of_nonneg_left hsmall (mesh_pos J (v - 3)).le
        _ = _ := mul_one _
    have hh := mul_lt_mul_of_pos_left hprev (by norm_num : (0 : ℝ) < 4)
    linarith only [hh, hfactor]
  · have ht : v - 3 = 0 := by omega
    simpa only [ht, mesh, Nat.mul_zero, pow_zero, one_div_one] using hδ

/-- The resolved endpoint loses at most three native blocks and one
binary bit from the actual ORIGINAL relative clock. -/
theorem native_reserved_endpoint_bits {N d J v : ℕ}
    (hmesh : mesh J v ≤ 2 * mesh N d) :
    N * d ≤ J * (v - 3) + 3 * J + 1 := by
  have hh : mesh 1 (J * v + 1) ≤ mesh N d := by
    have he : mesh 1 (J * v + 1) = mesh J v / 2 := by
      simp only [mesh, one_mul, pow_add, pow_one]
      rw [div_mul_eq_div_div]
    rw [he]
    linarith only [hmesh]
  have hbits : N * d ≤ J * v + 1 := by
    simpa only [one_mul] using
      Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.bit_depth_le_of_mesh_le hh
  have hv : v ≤ (v - 3) + 3 := by omega
  have hm := Nat.mul_le_mul_left J hv
  rw [Nat.mul_add, Nat.mul_comm J 3] at hm
  omega

/-- The dyadic chart clock satisfies every incidence-width and original
lower-scale condition required by the full profile estimate. -/
theorem tubeClockScale_geometry {N a₀ k qL : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρq : ρ ≤ mesh N qL) (hfit : a₀ + k ≤ qL) :
    0 < tubeClockScale N a₀ k qL ∧ ρ ≤ tubeClockScale N a₀ k qL ∧
      ρ / (4 * twidth N a₀ k) ≤ tubeClockScale N a₀ k qL ∧ ρ ≤ twidth N a₀ k := by
  have hσ : 0 < tubeClockScale N a₀ k qL := mesh_pos _ _
  have hσ1 : tubeClockScale N a₀ k qL ≤ 1 := by
    have hh := mesh_mono N (Nat.zero_le (qL - (a₀ + k)))
    simpa only [tubeClockScale, mesh, Nat.mul_zero, pow_zero, one_div_one] using hh
  have hw := twidth_pos N a₀ k
  have hw1 : twidth N a₀ k ≤ 1 := by
    unfold twidth
    have hh := mul_le_mul (SupercriticalChart.Chart.smesh_le_one N k)
      (SupercriticalChart.Chart.cside_le_one N a₀)
      (SupercriticalChart.Chart.cside_pos N a₀).le (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using hh
  have hp := hρq.trans_eq (tubeClockScale_factor hfit).symm
  refine ⟨hσ, hp.trans (mul_le_of_le_one_left hσ.le hw1), ?_,
    hp.trans (mul_le_of_le_one_right hw.le hσ1)⟩
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hw)).mpr
  have hprod := mul_nonneg hw.le hσ.le
  nlinarith only [hp, hprod]

/-- A macroscopic relative clock is exactly the upper scale condition
used by the uniform full-profile estimate, in original logarithmic units. -/
theorem tubeClockScale_le_rpow {N a₀ k qL : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 < ρ) (hfit : a₀ + k ≤ qL)
    (hdepth : ℓ * Real.log (1 / ρ) ≤ ((qL : ℝ) - a₀ - k) * ((N : ℝ) * Real.log 2)) :
    tubeClockScale N a₀ k qL ≤ ρ ^ ℓ := by
  apply (Real.log_le_log_iff (mesh_pos _ _) (Real.rpow_pos_of_pos hρ _)).mp
  rw [Submission.Obl.br3_rw_multiscale_of_expansion.log_mesh,
    Real.log_rpow hρ, Nat.cast_sub hfit, Nat.cast_add]
  simp only [one_div, Real.log_inv] at hdepth
  nlinarith only [hdepth]

/-- At the dyadic terminal clock the recovered native point-prefix
entropy is bounded by the absolute constant log567, under ANY old law. -/
theorem tubeClockScale_prefix_recovery {N a₀ k qL J t : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (hfit : a₀ + k ≤ qL) (hmesh : tubeClockScale N a₀ k qL ≤ mesh J t)
    (hbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) :
    conditional (tableMeasure q)
      (chartPrefixObservation N a₀ k J t (tubeClockScale N a₀ k qL) P T)
      (fun ω => (cLab N qL P T ω, tubeObservation N a₀ k P T ω)) ≤ Real.log 567 := by
  simpa only [tubeClockScale, show (9 : ℝ) * (4 * 1 + 17) * (1 + 2) = 567 by norm_num] using
    native_prefix_original_grid_ambiguity (B := 1) (mesh_pos _ _) (by norm_num) hmesh
      (tubeClockScale_recovery_fit hfit hmesh) hbox q hq hq1

end Submission.Obl.br3_ren_wang.WeightedChart
