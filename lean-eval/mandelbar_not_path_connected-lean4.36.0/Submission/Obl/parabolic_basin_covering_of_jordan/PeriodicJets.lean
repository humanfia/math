import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Dynamics

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open parabolic_characteristic_component_properties

/-- Simple parabolicity is transported by a commuting local holomorphic coordinate. -/
lemma simple_parabolic_at_commuting_image {F H : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hH : Differentiable ℂ H)
    (hcomm : Function.Commute F H) (hfix : F z = z)
    (hd : deriv F z = 1) (hd2 : deriv (deriv F) z ≠ 0) (hHne : deriv H z ≠ 0) :
    F (H z) = H z ∧ deriv F (H z) = 1 ∧ deriv (deriv F) (H z) ≠ 0 := by
  have he : F ∘ H = H ∘ F := funext hcomm
  have hdH : deriv F (H z) = 1 := by
    have hh := congrArg (fun f : ℂ → ℂ => deriv f z) he
    rw [deriv_comp z (hF _) (hH _), deriv_comp z (hH _) (hF _), hfix, hd] at hh
    apply mul_right_cancel₀ hHne
    simpa only [one_mul, mul_one] using hh
  refine ⟨(hcomm z).trans (congrArg H hfix), hdH, ?_⟩
  have hh := congrArg (fun f : ℂ → ℂ => iteratedDeriv 2 f z) he
  rw [iteratedDeriv_comp_two (hF.contDiff.contDiffAt (x := H z)) hH.contDiff.contDiffAt,
    iteratedDeriv_comp_two (hH.contDiff.contDiffAt (x := F z)) hF.contDiff.contDiffAt,
    hfix, hd, hdH, iteratedDeriv_two_eq, iteratedDeriv_two_eq] at hh
  intro hzero
  rw [hzero] at hh
  apply mul_ne_zero hHne hd2
  linear_combination -hh

lemma derivative_iterate_nonzero_of_periodic_multiplier_one {g : ℂ → ℂ} {z : ℂ} {k : ℕ}
    (hg : Differentiable ℂ g) (hk : 0 < k) (hfix : g^[k] z = z)
    (hd : deriv (g^[k]) z = 1) (m : ℕ) : deriv (g^[m]) z ≠ 0 := by
  have hbig : deriv (g^[k * m]) z = 1 := by
    rw [Function.iterate_mul]
    have hh := ((hg.iterate k z).hasDerivAt.iterate z hfix m).deriv
    simpa only [hd, one_pow] using hh
  have he : g^[k * m] = g^[(k - 1) * m] ∘ g^[m] := by
    rw [← Function.iterate_add]
    congr 1
    calc
      k * m = ((k - 1) + 1) * m := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) * m + m := by ring
  rw [he, deriv_comp z (hg.iterate _ _) (hg.iterate _ _)] at hbig
  intro hzero
  rw [hzero, mul_zero] at hbig
  exact zero_ne_one hbig

/-- All points of the period-five cycle are simple parabolic for each positive
iterate of the holomorphic return map. -/
lemma cycle_simple_parabolic {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv (returnMap c) z = 1) (hd2 : deriv (deriv (returnMap c)) z ≠ 0)
    (j q : ℕ) (hq : 0 < q) :
    let a := (Tantibar c)^[j] z
    (returnMap c)^[q] a = a ∧ deriv ((returnMap c)^[q]) a = 1 ∧
      deriv (deriv ((returnMap c)^[q])) a ≠ 0 := by
  let g : ℂ → ℂ := (Submission.Seed.Mandelbar.secondIterate c).eval
  have hg : Differentiable ℂ g := Polynomial.differentiable _
  have hF : returnMap c = g^[5] := Submission.Seed.Mandelbar.iterate_two_mul c 5
  have hfixF : returnMap c z = z := returnMap_fixed hfix
  have hgne : deriv (g^[3 * j]) z ≠ 0 :=
    derivative_iterate_nonzero_of_periodic_multiplier_one hg (by norm_num : 0 < 5)
      (hF ▸ hfixF) (hF ▸ hd) (3 * j)
  have hcomm : Function.Commute (returnMap c) (g^[3 * j]) := by
    rw [hF]
    exact Function.Commute.iterate_iterate_self g 5 (3 * j)
  have he : g^[3 * j] z = (Tantibar c)^[j] z := by
    rw [← Submission.Seed.Mandelbar.iterate_two_mul c (3 * j)]
    rw [show 2 * (3 * j) = j + 5 * j by omega, Function.iterate_add_apply,
      Function.iterate_mul]
    rw [IsFixedPt.iterate hfix j]
  obtain ⟨hafix, had, had2⟩ := simple_parabolic_at_commuting_image
    (differentiable_returnMap c) (hg.iterate (3 * j)) hcomm hfixF hd hd2 hgne
  rw [he] at hafix had had2
  refine ⟨IsFixedPt.iterate hafix q, ?_, ?_⟩
  · simpa only [had, one_pow] using
      ((differentiable_returnMap c _).hasDerivAt.iterate _ hafix q).deriv
  · rw [parabolic_iterate_second_deriv (differentiable_returnMap c) hafix had]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)) had2

end Submission.Obl.parabolic_basin_covering_of_jordan
