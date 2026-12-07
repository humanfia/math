import Submission.Port.RealIrreducible
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Metric
open scoped Topology

namespace Submission.Obl.relative_characteristic_wake

/-- Separate an open part of a closed locus from a point of its relative complement.
The frontier inside the ambient set belongs to both relative closures. -/
theorem exists_relative_wake {X : Type*} [PseudoMetricSpace X]
    {M L H : Set X} {x y : X} (hL : IsClosed L) (hH : IsOpen H)
    (hHL : H ⊆ L) (hx : x ∈ H) (hyM : y ∈ M) (hyL : y ∉ L) :
    ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ y ∉ closure B ∧ H ⊆ B ∧
      ∀ c ∈ frontier B ∩ M, c ∈ L ∩ closure (M \ L) := by
  let N := M \ L
  let B := {c : X | infDist c L < infDist c N}
  have hLne : L.Nonempty := ⟨x, hHL hx⟩
  have hNne : N.Nonempty := ⟨y, hyM, hyL⟩
  have hB : IsOpen B := isOpen_lt (continuous_infDist_pt L) (continuous_infDist_pt N)
  have hclB : closure B ⊆ {c : X | infDist c L ≤ infDist c N} :=
    closure_minimal (fun _ h => (show infDist _ L ≤ infDist _ N from le_of_lt h))
      (isClosed_le (continuous_infDist_pt L) (continuous_infDist_pt N))
  have hHN : closure N ⊆ Hᶜ :=
    closure_minimal (fun c hc hcH => hc.2 (hHL hcH)) hH.isClosed_compl
  have hHB : H ⊆ B := by
    intro c hc
    change infDist c L < infDist c N
    rw [infDist_zero_of_mem (hHL hc)]
    exact (infDist_pos_iff_notMem_closure hNne).1 (fun h => hHN h hc)
  refine ⟨B, hB, hHB hx, ?_, hHB, ?_⟩
  · intro hy
    have hpos := (hL.notMem_iff_infDist_pos hLne).1 hyL
    have hle := hclB hy
    change infDist y L ≤ infDist y N at hle
    rw [infDist_zero_of_mem (show y ∈ N from ⟨hyM, hyL⟩)] at hle
    exact (not_le_of_gt hpos) hle
  · rintro c ⟨hc, hcM⟩
    have hle := hclB hc.1
    have hnot : ¬ infDist c L < infDist c N := by
      intro h
      exact hc.2 (by rwa [hB.interior_eq])
    have heq : infDist c L = infDist c N := le_antisymm hle (not_lt.mp hnot)
    have hzL : infDist c L = 0 := by
      by_cases hcL : c ∈ L
      · exact infDist_zero_of_mem hcL
      · rw [heq]
        exact infDist_zero_of_mem (show c ∈ N from ⟨hcM, hcL⟩)
    exact ⟨(hL.mem_iff_infDist_zero hLne).2 hzL,
      (mem_closure_iff_infDist_zero hNne).2 (heq.symm.trans hzL)⟩

end Submission.Obl.relative_characteristic_wake
