import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

/-- Uniform convergence on one fundamental interval upgrades the translation
equation for a parametrized orbit to a limit along the whole real ray. -/
lemma tendsto_ray_of_uniform_iterates {X : Type*} [PseudoMetricSpace X]
    {ψ : ℝ → X} {F : X → X} {z : X} {a : ℝ}
    (hstep : ∀ x : ℝ, a ≤ x → ψ (x + 1) = F (ψ x))
    (hlim : TendstoUniformlyOn (fun n : ℕ => F^[n]) (fun _ => z) atTop
      (ψ '' Icc a (a + 1))) :
    Tendsto ψ atTop (𝓝 z) := by
  have hiter : ∀ n : ℕ, ∀ x : ℝ, a ≤ x → ψ (x + n) = F^[n] (ψ x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        hstep (x + n) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]),
        ih x hx, Function.iterate_succ_apply']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hlim) ε hε)
  refine ⟨a + N, fun x hx => ?_⟩
  let n : ℕ := ⌊x - a⌋₊
  have hx0 : 0 ≤ x - a := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hn : N ≤ n := Nat.le_floor (by linarith)
  have hfloor : (n : ℝ) ≤ x - a := Nat.floor_le hx0
  have hceil : x - a < (n : ℝ) + 1 := Nat.lt_floor_add_one (x - a)
  have hy : x - n ∈ Icc a (a + 1) := ⟨by linarith, by linarith⟩
  have hval : ψ x = F^[n] (ψ (x - n)) := by
    simpa only [sub_add_cancel] using hiter n (x - n) hy.1
  rw [hval, dist_comm]
  exact hN n hn _ ⟨x - n, hy, rfl⟩

end Submission.Obl.parabolic_point_separates_basin_from_equator
