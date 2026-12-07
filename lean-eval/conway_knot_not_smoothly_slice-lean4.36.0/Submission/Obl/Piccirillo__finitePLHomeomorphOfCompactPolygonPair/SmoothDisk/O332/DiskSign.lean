import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O154.NonzeroSign
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O296.Certificate
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O296.DiskTopology
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_disk_side, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskSign.lean:14-25, lib 73afa41051ce.
theorem exists_disk_side (hq : Continuous q) (hρ : Continuous ρ)
    (hzero : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z : Disk, ‖(z : ℂ)‖ < 1 → s * ρ (q (d z)) < 0 := by
  have hc : IsPreconnected {z : Disk | ‖(z : ℂ)‖ < 1} := by
    simpa using (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_separator_core_disk_innermost_ball.disk_open_image_properties
      (ContinuousMap.id Disk)).1
  have hn (z : Disk) (hz : ‖(z : ℂ)‖ < 1) : ρ (q (d z)) ≠ 0 :=
    fun h => hz.ne ((hzero z).mp h)
  rcases Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_crossing_empty_bigon.nonzero_sign_of_preconnected hc
    ((hρ.comp (hq.comp d.continuous)).continuousOn) hn with hp | hm
  · exact ⟨-1, Or.inr rfl, fun z hz => by simpa using neg_neg_of_pos (hp z hz)⟩
  · exact ⟨1, Or.inl rfl, fun z hz => by simpa using hm z hz⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_interior_mem_open, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskSign.lean:27-32, lib 73afa41051ce.
theorem exists_interior_mem_open {N : Set Disk} (hN : IsOpen N) (hNe : N.Nonempty) :
    ∃ z ∈ N, ‖(z : ℂ)‖ < 1 := by
  have hd : Dense {z : Disk | ‖(z : ℂ)‖ < 1} := dense_iff_closure_eq.mpr
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_separator_core_disk_innermost_ball.disk_interior_dense
  obtain ⟨z, hz, hzN⟩ := hd.exists_mem_open hN hNe
  exact ⟨z, hzN, hz⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace AmbientFamily
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.AmbientFamily.nonpos_iff, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskSign.lean:37-58, lib 73afa41051ce.
lemma nonpos_iff (H : AmbientFamily A q ρ) (hq : Continuous q) (hρ : Continuous ρ)
    (s : ℝ) (a : A) (y : Y) : s * ρ (q (H.map a y)) ≤ 0 ↔ s * ρ (q y) ≤ 0 := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases hy : ρ (q y) = 0
  · rw [(H.level a y).mpr hy, hy]
  let g : A → ℝ := fun b => s * ρ (q (H.map b y))
  have hg : Continuous g := continuous_const.mul
    (hρ.comp (hq.comp (H.continuous.comp (continuous_id.prodMk continuous_const))))
  have hn : ∀ b ∈ (univ : Set A), g b ≠ 0 := fun b _ =>
    mul_ne_zero hs (fun h => hy ((H.level b y).mp h))
  have h₀ : g 0 = s * ρ (q y) := by simp [g, H.zero]
  rcases Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_crossing_empty_bigon.nonzero_sign_of_preconnected
    isPreconnected_univ hg.continuousOn hn with hp | hm
  · have hpa := hp a (mem_univ _)
    have hp₀ := hp 0 (mem_univ _)
    rw [h₀] at hp₀
    exact iff_of_false (not_le_of_gt hpa) (not_le_of_gt hp₀)
  · have hma := hm a (mem_univ _)
    have hm₀ := hm 0 (mem_univ _)
    rw [h₀] at hm₀
    exact iff_of_true (le_of_lt hma) (le_of_lt hm₀)

end AmbientFamily
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
