import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.SlitEscape
import Submission.Obl.parabolic_basin_jordan_boundary.FiniteCycleIsolation

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary
open parabolic_basin_covering_of_jordan

/-- A forward-translated Julia curve cannot escape every compact part of a
domain whose Julia boundary consists only of the marked simple parabolic cycle. -/
lemma no_julia_curve_in_cycle_bounded_inverse_domain {c z : ℂ} {E : ℝ → ℂ}
    {D : Set ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv (returnMap c) z = 1)
    (hd2 : deriv (deriv (returnMap c)) z ≠ 0)
    (hJulia : ∀ t : ℝ, E t ∈ frontier (filledJulia c))
    (hcycle : ∀ t : ℝ, E t ∉ markedCycle c z)
    (hforward : ∀ (t : ℝ) (n : ℕ), (returnMap c)^[n] (E t) = E (t + n))
    (hDo : IsOpen D) (hED : ∀ t : ℝ, E t ∈ D)
    (hboundary : frontier D ∩ frontier (filledJulia c) ⊆ markedCycle c z)
    (hproper : ∀ K : Set ℂ, IsCompact K → K ⊆ D →
      ∀ᶠ t : ℝ in atTop, E t ∉ K) : False := by
  classical
  let J := frontier (filledJulia c)
  let F := returnMap c
  let S := markedCycle c z
  have hJ : IsCompact J := (isCompact_filledJulia c).of_isClosed_subset
    isClosed_frontier (isClosed_filledJulia c).frontier_subset
  have hS : S.Finite := finite_range _
  have hSj : ∀ j : Fin 5,
      F ((Tantibar c)^[j.val] z) = (Tantibar c)^[j.val] z ∧
      deriv F ((Tantibar c)^[j.val] z) = 1 ∧
      deriv (deriv F) ((Tantibar c)^[j.val] z) ≠ 0 := by
    intro j
    simpa only [Function.iterate_one] using
      cycle_simple_parabolic hfix hd hd2 j.val 1 (by norm_num)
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
    (continuous_returnMap c) hfixed hR
  let O : Set ℂ := ⋃ a : S, ball (a : ℂ) r
  have hOo : IsOpen O := isOpen_iUnion (fun _ => isOpen_ball)
  have hSO : S ⊆ O := fun w hw =>
    mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self hr⟩
  let K := (J ∩ closure D) \ O
  have hK : IsCompact K := (hJ.inter_right isClosed_closure).diff hOo
  have hKD : K ⊆ D := by
    intro w hw
    by_contra hwD
    have hwfront : w ∈ frontier D := by
      rw [frontier, hDo.interior_eq]
      exact ⟨hw.1.2, hwD⟩
    exact hw.2 (hSO (hboundary ⟨hwfront, hw.1.1⟩))
  have hevent : ∀ᶠ t : ℝ in atTop, E t ∈ O := by
    filter_upwards [hproper K hK hKD] with t ht
    by_contra hn
    exact ht ⟨⟨hJulia t, subset_closure (hED t)⟩, hn⟩
  have heventN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hevent
  obtain ⟨N, hN⟩ := eventually_atTop.mp heventN
  have hstay : ∀ n : ℕ, ∃ a ∈ S, F^[n] (E (N : ℝ)) ∈ closedBall a r := by
    intro n
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hN (N + n) (by omega))
    refine ⟨a, a.property, ?_⟩
    rw [hforward]
    simpa only [Nat.cast_add] using ball_subset_closedBall ha
  obtain ⟨a, ha, hstay_a⟩ := hno_jump (E (N : ℝ)) hstay
  have heq := hiso a ha (E (N : ℝ)) (hJulia _) (fun n =>
    closedBall_subset_closedBall hrR (hstay_a n))
  exact hcycle N (heq.symm ▸ ha)

end Submission.Obl.repelling_equator_orbit_meets_basin
