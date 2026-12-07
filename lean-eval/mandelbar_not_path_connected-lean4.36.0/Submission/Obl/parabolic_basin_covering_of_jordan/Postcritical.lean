import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.NormalLimits
import Submission.Obl.parabolic_basin_covering_of_jordan.InverseBranches
import Submission.Obl.parabolic_characteristic_component_properties.Dynamics

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open parabolic_characteristic_component_properties

/-- The closed forward orbit of the critical value. -/
def postcritical (c : ℂ) : Set ℂ :=
  closure (range (fun n : ℕ => (Tantibar c)^[n] c))

lemma critical_return_iterate_value {c w : ℂ} {n : ℕ}
    (hd : deriv ((returnMap c)^[n]) w = 0) :
    (returnMap c)^[n] w ∈ range (fun m : ℕ => (Tantibar c)^[m] c) := by
  obtain ⟨k, hk, hkd⟩ := critical_of_iterate (differentiable_returnMap c) n w hd
  obtain ⟨j, hj, hj0⟩ := critical_returnMap_hits_zero hkd
  have hzero : (Tantibar c)^[j + 10 * k] w = 0 := by
    rw [Function.iterate_add_apply, ← returnMap_iterate]
    exact hj0
  have he : 10 * n = (10 * n - (j + 10 * k + 1)) + (j + 10 * k + 1) := by omega
  refine ⟨10 * n - (j + 10 * k + 1), ?_⟩
  rw [returnMap_iterate, he, Function.iterate_add_apply, Function.iterate_succ_apply', hzero]
  simp only [Tantibar, map_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Nat.add_sub_cancel_right]

lemma return_iterate_polynomial (c : ℂ) (n : ℕ) :
    ∃ p : Polynomial ℂ, p.eval = (returnMap c)^[n] := by
  let q := Submission.Seed.Mandelbar.secondIterate c
  refine ⟨q.comp^[5 * n] Polynomial.X, funext fun w => ?_⟩
  rw [Polynomial.iterate_comp_eval, Polynomial.eval_X, returnMap_iterate,
    show 10 * n = 2 * (5 * n) by omega, Submission.Seed.Mandelbar.iterate_two_mul]

lemma norm_le_max_norm_iterate (c w : ℂ) (n : ℕ) :
    ‖w‖ ≤ max (‖c‖ + 2) ‖(Tantibar c)^[n] w‖ := by
  by_cases hw : ‖w‖ ≤ ‖c‖ + 2
  · exact hw.trans (le_max_left _ _)
  · have hh := linear_escape (le_of_not_ge hw) n
    exact (show ‖w‖ ≤ ‖(Tantibar c)^[n] w‖ by
      linarith [Nat.cast_nonneg (α := ℝ) n]).trans (le_max_right _ _)

/-- Every periodic point on the basin boundary outside the postcritical closure
has repelling multiplier. -/
lemma periodic_repelling_of_not_postcritical {c a z : ℂ} {U : Set ℂ} {q : ℕ}
    (hq : 0 < q) (hfix : (returnMap c)^[q] a = a)
    (haU : a ∈ closure U) (haP : a ∉ postcritical c) (hzP : z ∈ postcritical c)
    (hbasin : ∀ w ∈ U, Tendsto (fun n => (returnMap c)^[n] w) atTop (𝓝 z)) :
    1 < ‖deriv ((returnMap c)^[q]) a‖ := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isClosed_closure.compl_mem_nhds haP)
  let D := ball a r
  have hD : D ⊆ (postcritical c)ᶜ := ball_subset_closedBall.trans hball
  have hDz : z ∉ closure D := by
    intro hz
    exact hball (closure_minimal ball_subset_closedBall isClosed_closedBall hz) hzP
  have hpoly (n : ℕ) : ∃ p : Polynomial ℂ, p.eval = ((returnMap c)^[q])^[n] := by
    obtain ⟨p, hp⟩ := return_iterate_polynomial c (q * n)
    exact ⟨p, hp.trans (Function.iterate_mul (returnMap c) q n)⟩
  have hinverses (n : ℕ) : ∃ g : ℂ → ℂ, g a = a ∧ DifferentiableOn ℂ g D ∧
      ∀ w ∈ D, ((returnMap c)^[q])^[n] (g w) = w := by
    obtain ⟨p, hp⟩ := hpoly n
    have hcritp : ∀ w : ℂ, p.eval w ∈ D → p.derivative.eval w ≠ 0 := by
      intro w hw hd
      have hd' : deriv ((returnMap c)^[q * n]) w = 0 := by
        rw [Function.iterate_mul, ← hp, Polynomial.deriv]
        exact hd
      have hP := subset_closure (critical_return_iterate_value hd')
      apply hD hw
      have he := congrFun hp w
      rw [← Function.iterate_mul] at he
      exact he.symm ▸ hP
    obtain ⟨g, hga, hgd, hge⟩ := polynomial_inverse_on_convex
      isOpen_ball (convex_ball a r) (mem_ball_self hr)
      ((congrFun hp a).trans (IsFixedPt.iterate hfix n)) hcritp
    exact ⟨g, hga, hgd, fun w hw => (congrFun hp (g w)).symm.trans (hge w hw)⟩
  choose G hGa hGd hGe using hinverses
  apply repelling_of_bounded_inverses isOpen_ball (convex_ball a r).isPreconnected
    (mem_ball_self hr) ((differentiable_returnMap c).iterate q) hfix hGd hGa hGe
    (M := max (‖c‖ + 2) (‖a‖ + r)) ?_ haU ?_ hDz
  · intro n w hw
    have hn := norm_le_max_norm_iterate c (G n w) (10 * (q * n))
    have he : (Tantibar c)^[10 * (q * n)] (G n w) = w := by
      rw [← returnMap_iterate, Function.iterate_mul]
      exact hGe n w hw
    rw [he] at hn
    apply hn.trans
    apply max_le_max_left
    have hnw := norm_add_le (w - a) a
    rw [sub_add_cancel] at hnw
    have hwr : ‖w - a‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    linarith
  · intro w hw
    have hqt : Tendsto (fun n : ℕ => q * n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
    simpa only [Function.comp_def, Function.iterate_mul] using (hbasin w hw).comp hqt

end Submission.Obl.parabolic_basin_covering_of_jordan
