module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Normed/Operator/Convergence.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter
open scoped Topology

namespace LinearMap

open _root_.LinearMap

theorem tendsto_apply_of_dense_of_norm_le {Scalar Index Space Target : Type*}
    [NormedField Scalar] [NormedAddCommGroup Space] [NormedSpace Scalar Space]
    [NormedAddCommGroup Target] [NormedSpace Scalar Target] {along : Filter Index}
    (good : Submodule Scalar Space) (hdense : Dense (good : Set Space))
    (sample : Index → Space →ₗ[Scalar] Target) (mean : Space →ₗ[Scalar] Target)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hsample : ∀ index test, ‖sample index test‖ ≤ bound * ‖test‖)
    (hmean : ∀ test, ‖mean test‖ ≤ bound * ‖test‖)
    (hgood : ∀ test ∈ good, Tendsto (fun index ↦ sample index test) along (𝓝 (mean test)))
    (test : Space) : Tendsto (fun index ↦ sample index test) along (𝓝 (mean test)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let delta := ε / (4 * (bound + 1))
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨approx, hmem, happ⟩ := Metric.mem_closure_iff.mp (hdense test) delta hdelta
  have hclose : bound * ‖test - approx‖ < ε / 4 := by
    have hn : ‖test - approx‖ < delta := by simpa only [dist_eq_norm] using happ
    calc
      _ ≤ bound * delta := mul_le_mul_of_nonneg_left hn.le hbound
      _ < (bound + 1) * delta := mul_lt_mul_of_pos_right (lt_add_one _) hdelta
      _ = ε / 4 := by dsimp [delta]; field_simp
  filter_upwards [(Metric.tendsto_nhds.mp (hgood approx hmem)) (ε / 2) (half_pos hε)]
    with index hindex
  have hfirst : dist (sample index test) (sample index approx) < ε / 4 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hsample _ _).trans_lt hclose
  have hlast : dist (mean approx) (mean test) < ε / 4 := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (hmean _).trans_lt hclose
  have htri := dist_triangle (sample index test) (sample index approx) (mean test)
  have htri' := dist_triangle (sample index approx) (mean approx) (mean test)
  linarith

end LinearMap

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
