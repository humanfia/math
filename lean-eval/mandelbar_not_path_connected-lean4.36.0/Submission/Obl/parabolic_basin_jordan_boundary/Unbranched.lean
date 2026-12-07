import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.Components

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

lemma mem_filledJulia_of_tantibar_mem {c w : ℂ} (hw : Tantibar c w ∈ filledJulia c) :
    w ∈ filledJulia c := by
  obtain ⟨M, hM⟩ := hw
  refine ⟨max ‖w‖ M, fun n => ?_⟩
  cases n with
  | zero => exact le_max_left _ _
  | succ n =>
      rw [Function.iterate_succ_apply]
      exact (hM n).trans (le_max_right _ _)

lemma iterate_mem_filledJulia_iff (c w : ℂ) (j : ℕ) :
    (Tantibar c)^[j] w ∈ filledJulia c ↔ w ∈ filledJulia c := by
  refine ⟨?_, fun hw => iterate_mem_filledJulia hw j⟩
  induction j generalizing w with
  | zero => exact id
  | succ j ih =>
      rw [Function.iterate_succ_apply]
      exact fun hw => mem_filledJulia_of_tantibar_mem (ih _ hw)

lemma iterate_mem_interior_filledJulia_iff (c w : ℂ) (j : ℕ) :
    (Tantibar c)^[j] w ∈ interior (filledJulia c) ↔ w ∈ interior (filledJulia c) := by
  refine ⟨fun hw => ?_, fun hw => mapsTo_interior_filledJulia c j hw⟩
  refine mem_interior.mpr ⟨(Tantibar c)^[j] ⁻¹' interior (filledJulia c), ?_,
    isOpen_interior.preimage ((continuous_tantibar c).iterate j), hw⟩
  intro v hv
  exact (iterate_mem_filledJulia_iff c v j).mp (interior_subset hv)

lemma critical_even_iterate_mem_interior_filledJulia {c z w : ℂ} {n : ℕ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hw : deriv ((Tantibar c)^[2 * n]) w = 0) :
    w ∈ interior (filledJulia c) := by
  have hc : c ∈ interior (filledJulia c) :=
    criticalTail_subset_interior_filledJulia hinj hfix hd hd2 ht ⟨0, rfl⟩
  obtain ⟨j, hj, hj0⟩ := critical_even_iterate_hits_zero hw
  apply (iterate_mem_interior_filledJulia_iff c w (j + 1)).mp
  rw [Function.iterate_succ_apply', hj0]
  simpa [Tantibar] using hc

lemma deriv_even_iterate_ne_zero_on_frontier_filledJulia {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (n : ℕ) (w : ℂ) (hw : w ∈ frontier (filledJulia c)) :
    deriv ((Tantibar c)^[2 * n]) w ≠ 0 := by
  intro hcrit
  exact hw.2 (critical_even_iterate_mem_interior_filledJulia hinj hfix hd hd2 ht hcrit)

end Submission.Obl.parabolic_basin_jordan_boundary
