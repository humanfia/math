import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_covering_of_jordan.BoundaryConvergence
import Submission.Obl.parabolic_basin_covering_of_jordan.CircleDynamics
import Submission.Obl.parabolic_basin_covering_of_jordan.ArcStart

open Set Filter Topology Function
open Submission.Obl.parabolic_basin_covering_of_jordan
open Submission.Obl.parabolic_characteristic_component_properties

set_option linter.unusedVariables false

theorem Submission.parabolic_basin_covering_of_jordan : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier U) → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (frontier U) (frontier U) → (∀ n : ℕ, ∀ w : ℂ, w ∈ frontier U → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n)) w ≠ 0) → (∀ V : Set ℂ, IsOpen V → z ∈ V → ∀ x : ℂ, x ∈ frontier U → ∃ n : ℕ, ∃ y : ℂ, y ∈ V ∩ frontier U ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) y = x) := by
  intro c z hcritOrbit hfix hperiod hd hd2 ht U hU hprops hJ hm hcrit V hVo hzV x hx
  obtain ⟨γ, hγ, hi, hγrange⟩ := hJ
  have hU' : U = connectedComponentIn (interior (basin (returnMap c) z)) c := by
    rw [basin_returnMap]
    exact hU
  have hzJ : z ∈ Set.range γ := by rw [hγrange]; exact hprops.2.2.2.2.1
  obtain ⟨v, hv⟩ := hzJ
  let t₀ : ℝ := Complex.arg (v : ℂ)
  have hP0 : γ (Circle.exp t₀) = z := by dsimp [t₀]; rw [Circle.exp_arg, hv]
  have hfixF : returnMap c z = z := returnMap_fixed hfix
  have hmap : Set.MapsTo (returnMap c) (Set.range γ) (Set.range γ) := by
    rw [hγrange]
    exact hm
  have hloc : ∀ w ∈ Set.range γ, ∃ s ∈ nhds w, Set.InjOn (returnMap c) s := by
    intro w hw
    obtain ⟨p, hp⟩ := return_iterate_polynomial c 1
    simp only [Function.iterate_one] at hp
    have hpd : p.derivative.eval w ≠ 0 := by
      rw [← Polynomial.deriv, hp]
      simpa only [Nat.mul_one, returnMap] using hcrit 1 w (hγrange ▸ hw)
    rw [← hp]
    exact polynomial_locally_injective hpd
  have hiso : ∀ᶠ w in nhds z, w ≠ z → (returnMap c)^[2] w ≠ w := by
    obtain ⟨p, hp⟩ := return_iterate_polynomial c 2
    have hjet := cycle_simple_parabolic hfix hd hd2 0 2 (by norm_num)
    simp only [Function.iterate_zero_apply] at hjet
    obtain ⟨hpfix, hpd, hpd2⟩ := hjet
    rw [← hp] at hpfix
    rw [← hp, Polynomial.deriv] at hpd
    have hpder : deriv p.eval = p.derivative.eval := by
      funext w
      exact Polynomial.deriv p
    rw [← hp, hpder, Polynomial.deriv] at hpd2
    rw [← hp]
    exact parabolic_isolated_fixed hpfix hpd hpd2
  obtain ⟨t₁, ht₁, hArc, hnon⟩ := exists_nonstationary_arc hγ hi
    (t₀ := t₀) (G := (returnMap c)^[2])
    (by rw [hP0]; exact hiso) (by rw [hP0]; exact hVo.mem_nhds hzV)
  have hland : ∀ a : ℂ,
      Filter.Tendsto (fun n : ℕ => ((returnMap c)^[2])^[n] (γ (Circle.exp t₁)))
        Filter.atTop (nhds a) →
      ∃ N : ℕ, ((returnMap c)^[2])^[N] (γ (Circle.exp t₁)) = a := by
    intro a hconv
    apply boundary_convergent_orbit_lands hU' hprops.1 hfix hd hd2 ht hm
      (by norm_num : 0 < 2) _ hconv
    rw [← hγrange]
    exact Set.mem_range_self _
  obtain ⟨n, y, hy, hxy⟩ := jordan_arc_covers_of_landing
    (continuous_returnMap c) hγ hi hmap hloc
    (show t₀ ≤ Real.pi from Complex.arg_le_pi (v : ℂ)) ht₁
    (by rw [hP0]; exact hfixF) hnon hland x (hγrange ▸ hx)
  obtain ⟨t, htmem, rfl⟩ := hy
  refine ⟨n, γ (Circle.exp t), ⟨hArc htmem, ?_⟩, ?_⟩
  · rw [← hγrange]
    exact Set.mem_range_self _
  · simpa only [returnMap_iterate, Function.comp_apply] using hxy
