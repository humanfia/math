import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeLabels
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)
open SupercriticalChart.Chart (cside)

/-- The actual original spatial parent of a native chart prefix, clipped
so its full ordinary window remains before the fixed poverty terminal. -/
def chartParentLevel (N a₀ k qL J j : ℕ) : ℕ :=
  min (a₀ + J * j / N) (qL - k)

/-- One explicit parent map satisfies all geometric hypotheses needed by
the simultaneous original-prefix pruning theorem, at every native level. -/
theorem chartParentLevel_bounds (N a₀ k qL J j : ℕ) (hfit : a₀ + k ≤ qL) :
    a₀ ≤ chartParentLevel N a₀ k qL J j ∧
    chartParentLevel N a₀ k qL J j + k ≤ qL ∧
    cside N a₀ * mesh J j ≤ mesh N (chartParentLevel N a₀ k qL J j) := by
  have hmin : chartParentLevel N a₀ k qL J j ≤ a₀ + J * j / N := min_le_left _ _
  have hcap : chartParentLevel N a₀ k qL J j ≤ qL - k := min_le_right _ _
  refine ⟨le_min (Nat.le_add_right _ _) (by omega), by omega, ?_⟩
  have hdiv : N * (J * j / N) ≤ J * j := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (J * j) N
  have hpow : N * (a₀ + J * j / N) ≤ N * a₀ + J * j := by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left hdiv _
  calc
    _ = 1 / (2 : ℝ) ^ (N * a₀ + J * j) := by
      simp only [cside, mesh, pow_add, one_div_mul_one_div]
    _ ≤ mesh N (a₀ + J * j / N) :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hpow)
    _ ≤ _ := mesh_mono N hmin

/-- Native levels use nested original parents, even after clipping at the
fixed terminal. Thus the same parent map works for every prefix at once. -/
theorem chartParentLevel_mono (N a₀ k qL J : ℕ) :
    Monotone (chartParentLevel N a₀ k qL J) := by
  intro i j hij
  exact min_le_min (Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.mul_le_mul_left J hij)) _) le_rfl

end Submission.Obl.br3_ren_wang.WeightedChart
