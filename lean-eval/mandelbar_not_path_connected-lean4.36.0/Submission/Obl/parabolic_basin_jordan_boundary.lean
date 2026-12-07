import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_jordan_boundary.JordanAssembly
import Submission.Obl.parabolic_basin_jordan_boundary.JuliaAssembly
import Submission.Obl.parabolic_basin_jordan_boundary.Components
import Submission.Obl.parabolic_basin_jordan_boundary.Fullness
import Submission.Obl.characteristic_basin_antiquadratic_cover.Connectivity
set_option linter.unusedVariables false

/-!
# `Submission.parabolic_basin_jordan_boundary`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.parabolic_basin_jordan_boundary`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/parabolic_basin_jordan_boundary/`
belong to this obligation.

The proof combines two independent halves:
* `julia_frontier_ulc`: the Julia set `frontier (filledJulia c)` is connected and uniformly
  locally connected (external rays land uniformly, by a pullback bootstrap with parabolic
  sectors at the marked cycle);
* `jordan_frontier_of_barrier`: a bounded simply connected domain whose frontier lies in such a
  barrier, surrounded by the connected basin of infinity, is a Jordan domain.

The same frozen statement is obligation o039 (child of o016) and obligation o037 (child of
o017); this one proof serves both.
-/

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.parabolic_basin_jordan_boundary

theorem Submission.parabolic_basin_jordan_boundary : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier U) := by
  intro c z hinj hfix hper hd hd2 ht U hU hgeom
  obtain ⟨hcU, hUo, hUc, hUb, hzU, hmap⟩ := hgeom
  have hU' : U = connectedComponentIn (interior
      (Submission.Obl.parabolic_characteristic_component_properties.basin
        (Submission.Obl.parabolic_characteristic_component_properties.returnMap c) z)) c := by
    simpa only [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap]
      using hU
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℂ ℂ (h ▸ hUb)
  have hsc : IsSimplyConnected U :=
    Submission.Obl.characteristic_basin_antiquadratic_cover.characteristic_basin_simplyConnected
      hfix hd hd2 hU' hcU hUo hUc hne hzU hmap
  obtain ⟨hJpre, hJulc⟩ := julia_frontier_ulc hinj hfix hper hd hd2 ht
  have hUK : U = connectedComponentIn (interior (filledJulia c)) c :=
    basin_component_eq_filledJulia_component hU' hcU
  have hUint : U ⊆ interior (filledJulia c) := by
    rw [hUK]
    exact connectedComponentIn_subset _ _
  have hKc : IsClosed (filledJulia c) := isClosed_filledJulia c
  have hJK : frontier (filledJulia c) ⊆ filledJulia c := hKc.frontier_subset
  have hJc : IsCompact (frontier (filledJulia c)) :=
    (isCompact_filledJulia c).of_isClosed_subset isClosed_frontier hJK
  have hfr : frontier U ⊆ frontier (filledJulia c) :=
    frontier_basin_component_subset_frontier_filledJulia hU' hcU
  have hUJ : Disjoint U (frontier (filledJulia c)) := by
    rw [Set.disjoint_left]
    intro w hwU hwJ
    exact hwJ.2 (hUint hwU)
  have hAunb : ¬ Bornology.IsBounded (filledJulia c)ᶜ := by
    intro hb
    apply NormedSpace.unbounded_univ ℂ ℂ
    rw [← Set.union_compl_self (filledJulia c)]
    exact (isCompact_filledJulia c).isBounded.union hb
  have hclU : closure U ⊆ filledJulia c :=
    closure_minimal (hUint.trans interior_subset) hKc
  have hAU : Disjoint (filledJulia c)ᶜ (closure U) :=
    Set.disjoint_left.mpr fun w hw hwU => hw (hclU hwU)
  have hfrA : frontier U ⊆ closure (filledJulia c)ᶜ := by
    intro w hw
    have := hfr hw
    rw [frontier_eq_closure_inter_closure] at this
    exact this.2
  exact jordan_frontier_of_barrier hUo hUc hUb hsc hJc hJpre hfr hUJ hJulc
    (isConnected_compl_filledJulia c).isPreconnected hAunb hAU hfrA
