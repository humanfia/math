
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chart

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_qBump, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Bump.lean:21-60, lib 73afa41051ce.
/-- **Bumps on `Y`** read through a local inverse of `q`. -/
theorem exists_qBump (hq : IsLocalHomeomorph q) {O : Set Y} (hO : IsOpen O) (hi : InjOn q O)
    {K : Set Y} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (ψ : Y → ℝ) (χ : E → ℝ) (K' : Set Y), ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ y ∈ O, ψ y = χ (q y)) ∧ IsCompact K' ∧ K' ⊆ O ∧ (∀ y ∉ K', ψ y = 0) ∧
      (∀ x ∉ q '' K', χ x = 0) ∧ ∀ y ∈ K, 0 < ψ y := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => 0, fun _ => 0, ∅, contDiff_const, fun _ => le_rfl, fun _ _ => rfl,
      isCompact_empty, empty_subset _, fun _ _ => rfl, fun _ _ => rfl,
      fun y _ => isEmptyElim y⟩
  obtain ⟨L, hL, hKL, hLO⟩ :=
    exists_compact_between (hK.image hq.continuous) (hq.isOpenMap O hO) (image_mono hKO)
  obtain ⟨χ, hχs, hχ, hχr⟩ :=
    (isOpen_interior : IsOpen (interior L)).exists_contDiff_support_eq (n := ⊤)
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => (hχr (mem_range_self x)).1
  have hLt : L ⊆ (qChart hq hO hi).target := hLO
  refine ⟨O.indicator (χ ∘ q), χ, (qChart hq hO hi).symm '' L, hχ, hχ0,
    fun y hy => indicator_of_mem hy _,
    hL.image_of_continuousOn ((qChart hq hO hi).continuousOn_symm.mono hLt), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact qChart_symm_mem hq hO hi (hLO hx)
  · intro y hy
    by_cases hyO : y ∈ O
    · rw [indicator_of_mem hyO]
      show χ (q y) = 0
      rw [← Function.notMem_support, hχs]
      intro hyL
      exact hy ⟨q y, interior_subset hyL, qChart_symm_q hq hO hi hyO⟩
    · exact indicator_of_notMem hyO _
  · intro x hx
    rw [← Function.notMem_support, hχs]
    intro hxL
    exact hx ⟨(qChart hq hO hi).symm x, ⟨x, interior_subset hxL, rfl⟩,
      q_qChart_symm hq hO hi (hLO (interior_subset hxL))⟩
  · intro y hy
    rw [indicator_of_mem (hKO hy)]
    have h1 : q y ∈ Function.support χ := by
      rw [hχs]
      exact hKL (mem_image_of_mem q hy)
    exact lt_of_le_of_ne (hχ0 _) (Function.mem_support.mp h1).symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
