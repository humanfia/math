import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.ConnectedPullbacks
import Submission.Obl.parabolic_basin_jordan_boundary.FiniteCycleIsolation

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

open parabolic_characteristic_component_properties parabolic_basin_covering_of_jordan

lemma iterate_mem_frontier_filledJulia_iff (c w : ℂ) (n : ℕ) :
    (Tantibar c)^[n] w ∈ frontier (filledJulia c) ↔ w ∈ frontier (filledJulia c) := by
  simp only [frontier, (isClosed_filledJulia c).closure_eq, Set.mem_sdiff,
    iterate_mem_filledJulia_iff, iterate_mem_interior_filledJulia_iff]

lemma preconnected_polynomial_fiber_subsingleton {p : Polynomial ℂ} {C : Set ℂ}
    (hp : 0 < p.natDegree) (hC : IsPreconnected C)
    (hconst : ∀ x ∈ C, ∀ y ∈ C, p.eval x = p.eval y) : C.Subsingleton := by
  intro x hx y hy
  have hne : p ≠ Polynomial.C (p.eval x) := by
    intro he
    rw [he, Polynomial.natDegree_C] at hp
    omega
  have hfinite : (p.eval ⁻¹' {p.eval x}).Finite := by
    simpa only [Polynomial.preimage_eval_singleton hne] using
      Polynomial.rootSet_finite (p - Polynomial.C (p.eval x)) ℂ
  have hsub : C ⊆ p.eval ⁻¹' {p.eval x} := fun v hv => hconst v hv x hx
  exact (hC.isDiscrete_iff_subsingleton.mp (hfinite.subset hsub).isDiscrete) hx hy

/-- No nontrivial Julia continuum can remain small under all forward return
iterates. Off-cycle pullbacks shrink, and an orbit staying near the cycle is
controlled by simple parabolic isolation. -/
lemma julia_positive_continuum_expansivity {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv (returnMap c) z = 1)
    (hd2 : deriv (deriv (returnMap c)) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : Set ℂ, IsPreconnected C →
      C ⊆ frontier (filledJulia c) →
      (∀ n : ℕ, ∀ x ∈ C, ∀ y ∈ C,
        dist ((returnMap c)^[n] x) ((returnMap c)^[n] y) ≤ δ) → C.Subsingleton := by
  classical
  let J := frontier (filledJulia c)
  let F := returnMap c
  let S := markedCycle c z
  have hJ : IsCompact J := (isCompact_filledJulia c).of_isClosed_subset
    isClosed_frontier (isClosed_filledJulia c).frontier_subset
  have hFm : ∀ n : ℕ, MapsTo (F^[n]) J J := by
    intro n w hw
    rw [show F^[n] w = (Tantibar c)^[10 * n] w from congrFun (returnMap_iterate c n) w]
    exact (iterate_mem_frontier_filledJulia_iff c w _).mpr hw
  have hS : S.Finite := finite_range _
  have hSj : ∀ j : Fin 5,
      F ((Tantibar c)^[j.val] z) = (Tantibar c)^[j.val] z ∧
      deriv F ((Tantibar c)^[j.val] z) = 1 ∧
      deriv (deriv F) ((Tantibar c)^[j.val] z) ≠ 0 := by
    intro j
    simpa only [Function.iterate_one] using cycle_simple_parabolic hfix hd hd2 j.val 1 (by norm_num)
  have hfixed : ∀ a ∈ S, F a = a := by
    rintro _ ⟨j, rfl⟩
    exact (hSj j).1
  choose ρ hρ hisolate using fun j : Fin 5 =>
    parabolic_julia_isolating_radius (hSj j).1 (hSj j).2.1 (hSj j).2.2
  obtain ⟨R, hR, hRρ⟩ := finite_positive_common_bound (Finset.univ : Finset (Fin 5))
    (r := ρ) (fun j _ => hρ j)
  have hiso : ∀ a ∈ S, ∀ w ∈ J,
      (∀ n : ℕ, F^[n] w ∈ closedBall a R) → w = a := by
    rintro _ ⟨j, rfl⟩ w hw hstay
    exact hisolate j w hw (fun n => closedBall_subset_closedBall
      (hRρ j (Finset.mem_univ _)) (hstay n))
  obtain ⟨r, hr, hrR, hno_jump⟩ := finite_fixed_set_no_jumps hS
    (continuous_returnMap c) hfixed (half_pos hR)
  let O : Set ℂ := ⋃ a : S, ball (a : ℂ) r
  have hO : IsOpen O := isOpen_iUnion (fun _ => isOpen_ball)
  let E := J \ O
  have hE : IsCompact E := hJ.diff hO
  have hEcycle : Disjoint E S := by
    apply Set.disjoint_left.mpr
    intro a ha haS
    exact ha.2 (mem_iUnion.mpr ⟨⟨a, haS⟩, mem_ball_self hr⟩)
  have hEP : Disjoint E (closure (criticalTail c)) := by
    apply Set.disjoint_left.mpr
    intro w hw hwP
    exact Set.disjoint_left.mp hEcycle hw
      (closure_criticalTail_inter_frontier_subset_cycle hinj hfix hd hd2 ht ⟨hwP, hw.1⟩)
  obtain ⟨d, hdpos, hshrink⟩ := small_preconnected_pullbacks_over_compact hE diff_subset hEP
  refine ⟨min d (R / 2), lt_min hdpos (half_pos hR), fun C hC hCJ hsmall => ?_⟩
  intro x hx y hy
  by_cases hevent : ∃ N : ℕ, ∀ n ≥ N, F^[n] x ∈ O
  · obtain ⟨N, hN⟩ := hevent
    have hstay : ∀ n : ℕ, ∃ a ∈ S, F^[n] (F^[N] x) ∈ closedBall a r := by
      intro n
      obtain ⟨a, ha⟩ := mem_iUnion.mp (hN (n + N) (by omega))
      exact ⟨a, a.property, by simpa only [Function.iterate_add_apply] using ball_subset_closedBall ha⟩
    obtain ⟨a, haS, hstay_a⟩ := hno_jump (F^[N] x) hstay
    have hconst : ∀ v ∈ C, F^[N] v = a := by
      intro v hv
      apply hiso a haS _ (hFm N (hCJ hv))
      intro n
      apply mem_closedBall.mpr
      have h₁ := hsmall (n + N) v hv x hx
      have h₂ := mem_closedBall.mp (hstay_a n)
      rw [← Function.iterate_add_apply] at h₂
      have htri := dist_triangle (F^[n + N] v) (F^[n + N] x) a
      have hbound := min_le_right d (R / 2)
      rw [← Function.iterate_add_apply]
      exact htri.trans (by linarith)
    apply preconnected_polynomial_fiber_subsingleton
      (p := evenPolynomial c (5 * N)) (by rw [natDegree_evenPolynomial]; positivity) hC _ hx hy
    intro v hv u hu
    simp only [eval_evenPolynomial, show 2 * (5 * N) = 10 * N by omega,
      ← returnMap_iterate]
    exact (hconst v hv).trans (hconst u hu).symm
  · push Not at hevent
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := hshrink ε hε
    obtain ⟨n, hn, hnO⟩ := hevent N
    have hnE : (Tantibar c)^[2 * (5 * n)] x ∈ E := by
      have hh : F^[n] x ∈ E := ⟨hFm n (hCJ hx), hnO⟩
      simpa only [F, returnMap_iterate, show 2 * (5 * n) = 10 * n by omega] using hh
    have hsmall' : ∀ v ∈ C,
        dist ((Tantibar c)^[2 * (5 * n)] v) ((Tantibar c)^[2 * (5 * n)] x) ≤ d := by
      intro v hv
      have hh := (hsmall n v hv x hx).trans (min_le_left d (R / 2))
      simpa only [returnMap_iterate, show 2 * (5 * n) = 10 * n by omega] using hh
    exact (hN (5 * n) (by omega) C hC x hx hnE hsmall' x hx y hy).le

end Submission.Obl.parabolic_basin_jordan_boundary
