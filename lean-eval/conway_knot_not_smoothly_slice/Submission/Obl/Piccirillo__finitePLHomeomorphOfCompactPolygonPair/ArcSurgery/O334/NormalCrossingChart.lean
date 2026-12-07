
import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Function Filter
open scoped Topology ContDiff
section LocalChart
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_smooth_chart_of_contDiffOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/NormalCrossingChart.lean:29-67, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o332 session x0641, commit 9857b2d, file
--     Submission/Obl/hs_neat_double_immersion_normal_position/NormalCrossingChart.lean (namespace renamed).
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean.
/-- Inverse function theorem chart of a map smooth on an open set, with source inside that set,
the map itself as forward map and smooth inverse on the whole target. -/
theorem exists_smooth_chart_of_contDiffOn {F : X → Y} {W : Set X} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ F W) {a : X} (ha : a ∈ W) {A : X ≃L[ℝ] Y}
    (hA : HasFDerivAt F (A : X →L[ℝ] Y) a) :
    ∃ e : OpenPartialHomeomorph X Y, a ∈ e.source ∧ e.source ⊆ W ∧ (∀ p, e p = F p) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hFa : ContDiffAt ℝ ∞ F a := hF.contDiffAt (hW.mem_nhds ha)
  let e₀ := hFa.toOpenPartialHomeomorph F hA (by simp)
  have ha₀ : a ∈ e₀.source := hFa.mem_toOpenPartialHomeomorph_source hA (by simp)
  -- points of `W` where the derivative is invertible
  let O := {p | p ∈ W ∧ (fderiv ℝ F p).IsInvertible}
  have hO : IsOpen O := by
    have hc : ContinuousOn (fderiv ℝ F) W := hF.continuousOn_fderiv_of_isOpen hW (by simp)
    have := hc.isOpen_inter_preimage hW
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := X) (F := Y))
    convert this using 1
    ext p
    exact Iff.rfl
  have haO : a ∈ O := ⟨ha, A, hA.fderiv.symm⟩
  let e := e₀.restrOpen O hO
  have he : ∀ p, e p = F p := fun p => rfl
  refine ⟨e, ⟨ha₀, haO⟩, fun p hp => hp.2.1, he, ?_, ?_⟩
  · intro p hp
    exact ((hF p hp.2.1).contDiffAt (hW.mem_nhds hp.2.1)).contDiffWithinAt.congr
      (fun q _ => he q) (he p)
  · intro y hy
    have hp : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨L, hL⟩ := hp.2.2
    have hFd : HasFDerivAt F (fderiv ℝ F (e.symm y)) (e.symm y) :=
      ((hF _ hp.2.1).differentiableWithinAt (by simp)).differentiableAt
        (hW.mem_nhds hp.2.1) |>.hasFDerivAt
    have hed : HasFDerivAt e (L : X →L[ℝ] Y) (e.symm y) := by
      rw [hL]
      exact hFd.congr_of_eventuallyEq (Eventually.of_forall fun q => he q)
    have hec : ContDiffAt ℝ ∞ e (e.symm y) :=
      ((hF _ hp.2.1).contDiffAt (hW.mem_nhds hp.2.1)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => he q)
    exact (e.contDiffAt_symm hy hed hec).contDiffWithinAt

end LocalChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
