import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.BasinBoundary
import Submission.Obl.parabolic_basin_covering_of_jordan.BasinIteration
import Submission.Obl.parabolic_basin_covering_of_jordan.OrbitClosure
import Submission.Obl.parabolic_basin_covering_of_jordan.PetalAbsorption
import Submission.Obl.parabolic_basin_covering_of_jordan.PeriodicJets
import Submission.Obl.parabolic_basin_covering_of_jordan.Repelling

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open parabolic_characteristic_component_properties

/-- A convergent return orbit on the immediate basin boundary must eventually
land on its limit. This applies to every positive iterate of the return map. -/
lemma boundary_convergent_orbit_lands {c z w a : ℂ} {U : Set ℂ} {q : ℕ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv (returnMap c) z = 1) (hd2 : deriv (deriv (returnMap c)) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hm : MapsTo (returnMap c) (frontier U) (frontier U))
    (hq : 0 < q) (hw : w ∈ frontier U)
    (hconv : Tendsto (fun n : ℕ => ((returnMap c)^[q])^[n] w) atTop (𝓝 a)) :
    ∃ N : ℕ, ((returnMap c)^[q])^[N] w = a := by
  have hUsub : U ⊆ interior (basin (returnMap c) z) := by
    rw [hU]
    exact connectedComponentIn_subset _ _
  have ha : a ∈ frontier U := isClosed_frontier.mem_of_tendsto hconv
    (Eventually.of_forall fun n => (hm.iterate q).iterate n hw)
  have hafix : (returnMap c)^[q] a = a :=
    isFixedPt_of_tendsto_iterate hconv ((continuous_returnMap c).iterate q).continuousAt
  have hbasin : ∀ v ∈ U, Tendsto (fun n : ℕ => (returnMap c)^[n] v) atTop (𝓝 z) :=
    fun v hv => interior_subset (hUsub hv)
  by_cases haP : a ∈ postcritical c
  · rcases postcritical_subset_orbit_union_cycle ht haP with haO | haC
    · obtain ⟨j, rfl⟩ := haO
      exact (critical_orbit_not_mem_frontier (hUsub hc) j (hU ▸ ha)).elim
    · obtain ⟨j, rfl⟩ := haC
      obtain ⟨_, haj, haj2⟩ := cycle_simple_parabolic hfix hd hd2 j.val q hq
      by_contra hland
      push Not at hland
      obtain ⟨p, hp⟩ := return_iterate_polynomial c q
      have hpfix : p.eval ((Tantibar c)^[j.val] z) = (Tantibar c)^[j.val] z :=
        (congrFun hp _).trans hafix
      rw [← hp, Polynomial.deriv] at haj
      have hpder : deriv p.eval = p.derivative.eval := by
        funext x
        exact Polynomial.deriv p
      rw [← hp, hpder, Polynomial.deriv] at haj2
      rw [← hp] at hconv hland
      have hinterior := polynomial_parabolic_absorption hpfix haj haj2 hconv hland
      have hUq : U = connectedComponentIn (interior (basin (p.eval) z)) c := by
        rw [hp, basin_iterate_eq (continuous_returnMap c) (returnMap_fixed hfix) hq]
        exact hU
      exact frontier_disjoint_interior_basin (hUq ▸ hw) hinterior
  · have hrep := periodic_repelling_of_not_postcritical hq hafix ha.1 haP
      (parabolic_mem_postcritical ht) hbasin
    exact eventually_fixed_of_tendsto_repelling
      ((differentiable_returnMap c).iterate q a) hafix hrep hconv

end Submission.Obl.parabolic_basin_covering_of_jordan
