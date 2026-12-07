import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z w : Disk}
namespace ImmersionChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.exists_recenter, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Recenter.lean:15-77, lib 73afa41051ce.
theorem exists_recenter (C : ImmersionChart q ρ d z) (hq : IsLocalHomeomorph q)
    (hzero : ∀ v : Disk, ρ (q (d v)) = 0 ↔ ‖(v : ℂ)‖ = 1)
    (hlevel : ‖(z : ℂ)‖ = 1 ∨ ∀ y ∈ C.O, ρ (q y) ≠ 0) (hw : w ∈ C.U) :
    ∃ C' : ImmersionChart q ρ d w, C'.U ⊆ C.U ∧ C'.O ⊆ C.O ∧
      (C'.φ : E → ℂ × ℝ) = C.φ := by
  have hwi : ‖(w : ℂ)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using w.property
  have hzi : ‖(z : ℂ)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  by_cases hzb : ‖(z : ℂ)‖ = 1
  · by_cases hwb : ‖(w : ℂ)‖ = 1
    · exact ⟨{ C with
        mem_U := hw
        mem_O := C.mapsTo hw
        interior := fun hi => False.elim (hi.ne hwb)
        boundary := fun _ => C.boundary hzb }, subset_rfl, subset_rfl, rfl⟩
    · have hwre : (C.φ (q (d w))).1.re < 0 := by
        have hb := C.boundary hzb (d w) (C.mapsTo hw)
        refine lt_of_le_of_ne (hb.1.mp ⟨w, hw, rfl⟩).2 ?_
        intro heq
        exact hwb ((hzero w).mp (hb.2.mpr heq))
      let W := C.O ∩ {y | (C.φ (q y)).1.re < 0}
      have hW : IsOpen W := (Complex.continuous_re.comp_continuousOn
        (C.continuousOn_coordinates hq.continuous).fst).isOpen_inter_preimage C.open_O isOpen_Iio
      have hqW : IsOpen (q '' W) := hq.isOpenMap W hW
      let ψ := C.φ.restrOpen (q '' W) hqW
      have hsub : q '' W ⊆ C.φ.source := by
        rintro _ ⟨y, hy, rfl⟩
        exact C.mem_source hy.1
      have himage (y : Y) (hy : y ∈ W) :
          y ∈ d '' (C.U ∩ d ⁻¹' W) ↔ y ∈ d '' C.U := by
        constructor
        · rintro ⟨v, hv, h⟩
          exact ⟨v, hv.1, h⟩
        · rintro ⟨v, hv, h⟩
          exact ⟨v, ⟨hv, by change d v ∈ W; rwa [h]⟩, h⟩
      refine ⟨{
        U := C.U ∩ d ⁻¹' W
        O := W
        φ := ψ
        open_U := C.open_U.inter (hW.preimage d.continuous)
        mem_U := ⟨hw, C.mapsTo hw, hwre⟩
        inj_d := C.inj_d.mono inter_subset_left
        mapsTo := fun _ hv => hv.2
        open_O := hW
        mem_O := ⟨C.mapsTo hw, hwre⟩
        inj_q := C.inj_q.mono inter_subset_left
        source := (inter_eq_right.mpr hsub).symm
        smooth := C.smooth.mono inter_subset_left
        smooth_symm := C.smooth_symm.mono inter_subset_left
        interior := ?_
        boundary := fun hb => False.elim (hwb hb) }, inter_subset_left, inter_subset_left, rfl⟩
      intro _ y hy
      change y ∈ d '' (C.U ∩ d ⁻¹' W) ↔ (C.φ (q y)).2 = 0
      rw [himage y hy, (C.boundary hzb y hy.1).1]
      exact and_iff_left (le_of_lt hy.2)
  · have hzlt := lt_of_le_of_ne hzi hzb
    have hwb : ‖(w : ℂ)‖ ≠ 1 := by
      intro h
      exact (hlevel.resolve_left hzb) _ (C.mapsTo hw) ((hzero w).mpr h)
    exact ⟨{ C with
      mem_U := hw
      mem_O := C.mapsTo hw
      interior := fun _ => C.interior hzlt
      boundary := fun h => False.elim (hwb h) }, subset_rfl, subset_rfl, rfl⟩

end ImmersionChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
