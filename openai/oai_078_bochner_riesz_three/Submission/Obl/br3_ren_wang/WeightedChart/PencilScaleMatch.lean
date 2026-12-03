import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeLabels
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono mesh_window_factor)
open SupercriticalChart.Chart (smesh smesh_pos cside cside_le_one twidth twidth_pos)

/-- The original pencil prefix controlling a native ball of radius twice
its mesh. Two original dyadic bits pay the fourfold slope interval. -/
def pencilParentLevel (N k J j : ℕ) : ℕ := k + (J * j - 2) / N

/-- Actual original and native pencil scales match with only the fixed
block-size factor 2^(N+2). No profile or Frostman law is assumed here. -/
theorem pencilParentLevel_geometry {N k J j : ℕ} (hN : 0 < N) (hj : 2 ≤ J * j) :
    k ≤ pencilParentLevel N k J j ∧
    4 * smesh N k * mesh J j ≤ mesh N (pencilParentLevel N k J j) ∧
    mesh N (pencilParentLevel N k J j - k) ≤ (2 : ℝ) ^ (N + 2) * mesh J j := by
  let d := (J * j - 2) / N
  have hdiv : N * d ≤ J * j - 2 := by
    simpa only [d, Nat.mul_comm] using Nat.div_mul_le_self (J * j - 2) N
  have hmod := Nat.mod_lt (J * j - 2) hN
  have hdecomp := Nat.mod_add_div (J * j - 2) N
  have hlo : N * d + 2 ≤ J * j := by omega
  have hhi : J * j ≤ N * d + (N + 2) := by dsimp only [d]; omega
  have hpowlo : (2 : ℝ) ^ (N * d) * 4 ≤ (2 : ℝ) ^ (J * j) := by
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlo
    simpa only [pow_add, pow_two, show (2 : ℝ) * 2 = 4 by norm_num] using hh
  have hpowhi : (2 : ℝ) ^ (J * j) ≤ (2 : ℝ) ^ (N + 2) * (2 : ℝ) ^ (N * d) := by
    simpa only [pow_add, mul_comm] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhi
  have hinner : 4 * mesh J j ≤ mesh N d := by
    simp only [mesh, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul, mul_comm] using hpowlo
  have houter : mesh N d ≤ (2 : ℝ) ^ (N + 2) * mesh J j := by
    simp only [mesh, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hpowhi
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · change 4 * mesh N k * mesh J j ≤ mesh N (k + d)
    rw [mesh_window_factor N k (k + d) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    calc
      _ = mesh N k * (4 * mesh J j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner (mesh_pos N k).le
  · simpa only [pencilParentLevel, Nat.add_sub_cancel_left, d] using houter

/-- Every resolved native pencil prefix lies before the original fine
terminal. The chart's ACTUAL incidence/rounding scale supplies the original
resolution condition used by the pencil population cap. -/
theorem pencilParentLevel_resolved
    {N k a₀ J j n : ℕ} {ρ σ : ℝ}
    (hN : 0 < N) (hj : 2 ≤ J * j) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hchart : ρ / (4 * twidth N a₀ k) ≤ σ) (hσj : σ ≤ mesh J j)
    (hscale : mesh N n ≤ ρ / 4) :
    ρ ≤ mesh N (pencilParentLevel N k J j) ∧ pencilParentLevel N k J j < n := by
  have hgeom := (pencilParentLevel_geometry (k := k) hN hj).2.1
  have hR : 0 < smesh N k := smesh_pos N k
  have hρfit : ρ ≤ 4 * smesh N k * mesh J j := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (twidth_pos N a₀ k))).mp hchart
    calc
      ρ ≤ 4 * twidth N a₀ k * σ := by simpa only [mul_comm] using hh
      _ = (4 * smesh N k * σ) * cside N a₀ := by unfold twidth; ring
      _ ≤ (4 * smesh N k * σ) * 1 :=
        mul_le_mul_of_nonneg_left (cside_le_one N a₀) (by positivity)
      _ = 4 * smesh N k * σ := mul_one _
      _ ≤ _ := mul_le_mul_of_nonneg_left hσj (by positivity)
  have hresolved := hρfit.trans hgeom
  refine ⟨hresolved, ?_⟩
  by_contra hn
  have hm := mesh_mono N (le_of_not_gt hn)
  have hh := hresolved.trans (hm.trans hscale)
  linarith only [hh, hρ]

/-- The matched pencil level stays inside the actual shortened original
fine horizon n-a₀. Keeping the spatial scale in the comparison gives
this stronger statement, needed by a tail certified only to that horizon. -/
theorem pencilParentLevel_fine_horizon
    {N k a₀ J j n : ℕ} {ρ σ : ℝ}
    (hN : 0 < N) (hj : 2 ≤ J * j) (hρ : 0 < ρ)
    (hchart : ρ / (4 * twidth N a₀ k) ≤ σ) (hσj : σ ≤ mesh J j)
    (hscale : mesh N n ≤ ρ / 4) :
    ρ ≤ mesh N (a₀ + pencilParentLevel N k J j) ∧
      a₀ + pencilParentLevel N k J j < n := by
  have hgeom := (pencilParentLevel_geometry (k := k) hN hj).2.1
  have hρfit : ρ ≤ mesh N (a₀ + pencilParentLevel N k J j) := by
    calc
      ρ ≤ (4 * twidth N a₀ k) * σ := by
        simpa only [mul_comm] using
          (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (twidth_pos N a₀ k))).mp hchart
      _ ≤ (4 * twidth N a₀ k) * mesh J j :=
        mul_le_mul_of_nonneg_left hσj (mul_nonneg (by norm_num) (twidth_pos N a₀ k).le)
      _ = mesh N a₀ * (4 * smesh N k * mesh J j) := by
        change 4 * (smesh N k * mesh N a₀) * mesh J j = _
        ring
      _ ≤ mesh N a₀ * mesh N (pencilParentLevel N k J j) :=
        mul_le_mul_of_nonneg_left hgeom (mesh_pos N a₀).le
      _ = _ := by
        rw [mesh_window_factor N a₀ (a₀ + pencilParentLevel N k J j) (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
  refine ⟨hρfit, ?_⟩
  by_contra hn
  have hm := mesh_mono N (le_of_not_gt hn)
  have hh := hρfit.trans (hm.trans hscale)
  linarith only [hh, hρ]

end Submission.Obl.br3_ren_wang.WeightedChart
