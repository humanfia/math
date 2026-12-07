-- Adapted from LOT o012/x0151, ed16a0f, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/ProperPlacement.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.LocalMotion

/-! # Global ambient coordinates for strongly monotone page embeddings -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.SmoothPlacement

open Set
open scoped Manifold ContDiff NNReal RealInnerProductSpace

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [ProperSpace X]
  (e : SmoothPlacement X X)

theorem target_of_antilipschitz {k : ℝ≥0} (h : AntilipschitzWith k e.chart) :
    e.chart.target = univ := by
  have ht : range (e.chart : X → X) = e.chart.target := by
    ext x
    exact ⟨fun ⟨y,he⟩ ↦ he ▸ e.in_target y,fun hx ↦ ⟨e.chart.symm x,e.chart.right_inv hx⟩⟩
  have hp : IsProperMap (e.chart : X → X) := isProperMap_iff_tendsto_cocompact.mpr
    ⟨e.smooth.continuous, by simpa only [Metric.cobounded_eq_cocompact] using h.tendsto_cobounded⟩
  exact (show IsClopen e.chart.target from ⟨ht ▸ hp.isClosed_range,e.chart.open_target⟩).eq_univ
    ⟨e.chart 0,e.in_target 0⟩

theorem target_of_strongMonotone {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x y, ε * ‖x-y‖^2 ≤ ⟪e.chart x - e.chart y,x-y⟫) : e.chart.target = univ := by
  apply e.target_of_antilipschitz (k := ⟨ε⁻¹,(inv_pos.mpr hε).le⟩)
  apply antilipschitzWith_iff_le_mul_dist.mpr
  intro x y
  simp only [dist_eq_norm]
  change ‖x-y‖ ≤ ε⁻¹ * ‖e.chart x - e.chart y‖
  rw [← div_eq_inv_mul,le_div_iff₀ hε]
  rcases eq_or_ne x y with rfl|hne
  · simp
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu := (h x y).trans (real_inner_le_norm _ _)
  nlinarith

/-- The chart and its inverse are smooth on their whole ambient spaces. -/
def ofFullTarget (h : e.chart.target = univ) : X ≃ₘ[ℝ] X where
  toFun := e.chart
  invFun := e.chart.symm
  left_inv := e.inverse_left
  right_inv := fun y ↦ e.chart.right_inv (h.symm ▸ mem_univ y)
  contMDiff_toFun := e.smooth.contMDiff
  contMDiff_invFun := by
    have hi := e.smooth_inv
    rw [h] at hi
    exact (contDiffOn_univ.mp hi).contMDiff

end
end Submission.Obl.Surgery__localizedTetrahedronTori.SmoothPlacement
