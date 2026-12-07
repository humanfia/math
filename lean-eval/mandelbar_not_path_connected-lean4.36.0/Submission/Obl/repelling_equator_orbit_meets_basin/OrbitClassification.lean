import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.FatouExpansion
import Submission.Obl.repelling_equator_orbit_meets_basin.BasinCrossing
import Submission.Obl.parabolic_basin_jordan_boundary.FiniteCycleIsolation
import Submission.Obl.parabolic_basin_jordan_boundary.PullbackShrinking

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary
open parabolic_basin_covering_of_jordan
open normalized_fatou_coordinates_five marked_parabolic_fatou_reflection

/-- If an interior orbit avoids an open set containing the critical orbit, it
must eventually stay near the marked cycle. -/
lemma interior_return_eventually_near_cycle {c z w : ℂ} {G O : Set ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hw : w ∈ interior (filledJulia c))
    (hGo : IsOpen G) (hPG : criticalTail c ⊆ G)
    (havoid : ∀ n : ℕ, (returnMap c)^[n] w ∉ G)
    (hOo : IsOpen O) (hSO : markedCycle c z ⊆ O) :
    ∀ᶠ n : ℕ in atTop, (returnMap c)^[n] w ∈ O := by
  by_contra hn
  have hfreq : ∃ᶠ n : ℕ in atTop, (returnMap c)^[n] w ∉ O := by
    simpa only [Filter.Frequently, not_not] using hn
  have hex : ∀ n : ℕ, ∃ m ≥ n, (returnMap c)^[m] w ∉ O :=
    frequently_atTop.mp hfreq
  choose ν hν hνO using hex
  have hνt : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
  have hK := (isCompact_filledJulia c).diff hOo
  have hmem (n : ℕ) : (returnMap c)^[ν n] w ∈ filledJulia c \ O := by
    refine ⟨?_, hνO n⟩
    rw [returnMap_iterate]
    exact iterate_mem_filledJulia (interior_subset hw) _
  obtain ⟨q, hqK, k, hk, hqt⟩ := hK.tendsto_subseq hmem
  have hqP : q ∈ closure (criticalTail c) := by
    apply interior_even_cluster_postcritical (countable_postcritical_of_convergence ht) hw
      (ν := fun n => 5 * ν (k n))
    · exact tendsto_atTop_mono (fun n => by simp only [Function.comp_apply]; omega) (hνt.comp hk.tendsto_atTop)
    · simpa only [Function.comp_def, returnMap_iterate,
        show ∀ n : ℕ, 2 * (5 * n) = 10 * n by omega] using hqt
  have hqG : q ∉ G := hGo.isClosed_compl.mem_of_tendsto hqt
    (Eventually.of_forall fun n => havoid (ν (k n)))
  rw [closure_criticalTail ht] at hqP
  rcases hqP with hqP | hqS
  · exact hqG (hPG hqP)
  · exact hqK.2 (hSO hqS)

/-- A return orbit eventually near the marked cycle converges to one of its
points, since each is a simple parabolic fixed point of the return map. -/
lemma return_converges_to_cycle_of_near_cycle {c z w : ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hnear : ∀ O : Set ℂ, IsOpen O → markedCycle c z ⊆ O →
      ∀ᶠ n : ℕ in atTop, (returnMap c)^[n] w ∈ O) :
    ∃ j : Fin 5, Tendsto (fun n : ℕ => (returnMap c)^[n] w) atTop
      (𝓝 ((Tantibar c)^[j.val] z)) := by
  classical
  let F := returnMap c
  let S := markedCycle c z
  have hSj : ∀ j : Fin 5,
      F ((Tantibar c)^[j.val] z) = (Tantibar c)^[j.val] z ∧
      deriv F ((Tantibar c)^[j.val] z) = 1 ∧
      deriv (deriv F) ((Tantibar c)^[j.val] z) ≠ 0 := by
    intro j
    simpa only [Function.iterate_one] using
      cycle_simple_parabolic hz hd1 hd2 j.val 1 (by norm_num)
  have hlocal : ∀ j : Fin 5, ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ,
      (∀ n : ℕ, F^[n] v ∈ closedBall ((Tantibar c)^[j.val] z) r) →
      Tendsto (fun n : ℕ => F^[n] v) atTop (𝓝 ((Tantibar c)^[j.val] z)) := by
    intro j
    let p := evenPolynomial c 5
    have hp : p.eval = F := funext (eval_evenPolynomial c 5)
    have hpder : deriv p.eval = p.derivative.eval := funext (fun _ => Polynomial.deriv p)
    have hfix : p.eval ((Tantibar c)^[j.val] z) = (Tantibar c)^[j.val] z := by
      exact (congrFun hp _).trans (hSj j).1
    have hd : p.derivative.eval ((Tantibar c)^[j.val] z) = 1 := by
      rw [← Polynomial.deriv, hp]; exact (hSj j).2.1
    have hdd : p.derivative.derivative.eval ((Tantibar c)^[j.val] z) ≠ 0 := by
      rw [← Polynomial.deriv, ← hpder, hp]; exact (hSj j).2.2
    simpa only [hp] using parabolic_orbits_staying_near_converge hfix hd hdd
  choose ρ hρ hconv using hlocal
  obtain ⟨R, hR, hRρ⟩ := finite_positive_common_bound (Finset.univ : Finset (Fin 5))
    (r := ρ) (fun j _ => hρ j)
  have hfixed : ∀ a ∈ S, F a = a := by
    rintro _ ⟨j, rfl⟩
    exact (hSj j).1
  obtain ⟨r, hr, hrR, hstay⟩ := finite_fixed_set_no_jumps (finite_range _)
    (continuous_returnMap c) hfixed hR
  let O : Set ℂ := ⋃ a : S, ball (a : ℂ) r
  have hSO : S ⊆ O := fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self hr⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear O (isOpen_iUnion fun _ => isOpen_ball) hSO)
  obtain ⟨a, ⟨j, rfl⟩, haj⟩ := hstay (F^[N] w) (by
    intro n
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hN (n + N) (by omega))
    exact ⟨a, a.property, by simpa only [iterate_add_apply] using ball_subset_closedBall ha⟩)
  have hc := hconv j (F^[N] w) (fun n => closedBall_subset_closedBall
    (hrR.trans (hRρ j (Finset.mem_univ _))) (haj n))
  refine ⟨j, ?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [iterate_add_apply] using hc

/-- Every Fatou point eventually reaches the characteristic basin under an even
iterate. The return time here need not be divisible by ten. -/
lemma interior_eventually_even_characteristic {c z w : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hw : w ∈ interior (filledJulia c)) :
    ∃ n : ℕ, (Tantibar c)^[2 * n] w ∈
      connectedComponentIn (interior (basin (returnMap c) z)) c := by
  let V := connectedComponentIn (interior (basin (returnMap c) z)) c
  let G : Set ℂ := ⋃ n : ℕ, ((Tantibar c)^[2 * n]) ⁻¹' V
  have hVo : IsOpen V := isOpen_interior.connectedComponentIn
  have hGo : IsOpen G := isOpen_iUnion fun n =>
    hVo.preimage ((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (2 * n))
  have hperiod (j : ℕ) : (Tantibar c)^[5 * j] z = z :=
    (show IsPeriodicPt (Tantibar c) 5 z from hz).mul_const j
  have hPG : criticalTail c ⊆ G := by
    rintro _ ⟨j, rfl⟩
    have hconv : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n]
        ((Tantibar c)^[5 * j] c)) atTop (𝓝 z) := by
      have hh := (((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (5 * j)).tendsto z).comp
        (critical_even_tendsto ht)
      rw [hperiod] at hh
      convert hh using 1
      ext n
      dsimp only [Function.comp_apply]
      rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
    obtain ⟨k, hk⟩ := (convergent_nonlanding_eventually_in_characteristic hi hz hper hd1 hd2 ht
      hconv (fun n => by
        rw [← iterate_add_apply]
        exact iterate_c_ne hi hz _)).exists
    apply mem_iUnion.mpr
    refine ⟨5 * k + 2 * j, ?_⟩
    change (Tantibar c)^[2 * (5 * k + 2 * j)] ((Tantibar c)^[j] c) ∈ V
    change (Tantibar c)^[10 * k] ((Tantibar c)^[5 * j] c) ∈ V at hk
    rw [← iterate_add_apply] at hk ⊢
    simpa only [show 2 * (5 * k + 2 * j) + j = 10 * k + 5 * j by omega] using hk
  by_contra hnone
  have havoid : ∀ n : ℕ, (returnMap c)^[n] w ∉ G := by
    intro n hn
    obtain ⟨m, hm⟩ := mem_iUnion.mp hn
    apply hnone
    refine ⟨m + 5 * n, ?_⟩
    change (Tantibar c)^[2 * m] ((returnMap c)^[n] w) ∈ V at hm
    rw [returnMap_iterate, ← iterate_add_apply] at hm
    convert hm using 1 <;> congr 1 <;> omega
  obtain ⟨j, hj⟩ := return_converges_to_cycle_of_near_cycle hz hd1 hd2
    (fun O hOo hSO => interior_return_eventually_near_cycle ht hw hGo hPG havoid hOo hSO)
  let v := (Tantibar c)^[4 * j.val] w
  have hvconv : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] v) atTop (𝓝 z) := by
    have hh := (((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (4 * j.val)).tendsto
      ((Tantibar c)^[j.val] z)).comp hj
    have he : (Tantibar c)^[4 * j.val] ((Tantibar c)^[j.val] z) = z := by
      rw [← iterate_add_apply, show 4 * j.val + j.val = 5 * j.val by omega, hperiod]
    rw [he] at hh
    convert hh using 1
    ext n
    dsimp [v]
    rw [returnMap_iterate, ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
  have hfix10 : returnMap c z = z := hperiod 2
  have hzJ := parabolic_mem_frontier_filledJulia hfix10 hd1 hd2
  have hvne : ∀ n : ℕ, (Tantibar c)^[10 * n] v ≠ z := by
    intro n he
    apply hzJ.2
    rw [← he]
    apply (iterate_mem_interior_filledJulia_iff c v (10 * n)).mpr
    exact (iterate_mem_interior_filledJulia_iff c w (4 * j.val)).mpr hw
  obtain ⟨n, hn⟩ := (convergent_nonlanding_eventually_in_characteristic hi hz hper hd1 hd2 ht
    hvconv hvne).exists
  apply hnone
  refine ⟨5 * n + 2 * j.val, ?_⟩
  change (Tantibar c)^[10 * n] ((Tantibar c)^[4 * j.val] w) ∈ V at hn
  rw [← iterate_add_apply] at hn
  convert hn using 1 <;> congr 1 <;> omega

end Submission.Obl.repelling_equator_orbit_meets_basin
