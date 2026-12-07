import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.Postcritical

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open parabolic_characteristic_component_properties

lemma critical_phase_tendsto {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) (j : ℕ) :
    Tendsto (fun n : ℕ => (Tantibar c)^[5 * n + j] c) atTop
      (𝓝 ((Tantibar c)^[j] z)) := by
  have hh := (((continuous_tantibar c).iterate j).tendsto z).comp ht
  apply hh.congr
  intro n
  change (Tantibar c)^[j] ((Tantibar c)^[5 * n] c) = _
  rw [← Function.iterate_add_apply, Nat.add_comm]

lemma parabolic_mem_postcritical {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    z ∈ postcritical c :=
  mem_closure_of_tendsto ht (Eventually.of_forall fun n => mem_range_self (5 * n))

/-- The only accumulation points added to the critical orbit are the five
points of its limiting cycle. -/
lemma postcritical_subset_orbit_union_cycle {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    postcritical c ⊆ range (fun n : ℕ => (Tantibar c)^[n] c) ∪
      range (fun j : Fin 5 => (Tantibar c)^[j.val] z) := by
  let S : Fin 5 → Set ℂ := fun j => insert ((Tantibar c)^[j.val] z)
    (range (fun n : ℕ => (Tantibar c)^[5 * n + j.val] c))
  have hclosed : IsClosed (⋃ j : Fin 5, S j) :=
    isClosed_iUnion_of_finite (fun j => (critical_phase_tendsto ht j.val).isCompact_insert_range.isClosed)
  have hsub : range (fun n : ℕ => (Tantibar c)^[n] c) ⊆ ⋃ j : Fin 5, S j := by
    rintro _ ⟨n, rfl⟩
    refine mem_iUnion.mpr ⟨⟨n % 5, Nat.mod_lt _ (by norm_num)⟩, Or.inr ⟨n / 5, ?_⟩⟩
    change (Tantibar c)^[5 * (n / 5) + n % 5] c = (Tantibar c)^[n] c
    rw [show 5 * (n / 5) + n % 5 = n by omega]
  intro w hw
  obtain ⟨j, hj⟩ := mem_iUnion.mp (closure_minimal hsub hclosed hw)
  rcases hj with hj | ⟨n, hn⟩
  · exact Or.inr ⟨j, hj.symm⟩
  · exact Or.inl ⟨5 * n + j.val, hn⟩

end Submission.Obl.parabolic_basin_covering_of_jordan
