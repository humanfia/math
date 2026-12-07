import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Tube.lean:17-24, lib 73afa41051ce.
/-- Two functions smooth in the coordinates of the local homeomorphism `q` on the open set
`W`, with linearly independent differentials at every point of `W`. -/
def TubeFunctions {Y : Type*} [TopologicalSpace Y] (q : Y → E) (W : Set Y) (u v : Y → ℝ) :
    Prop :=
  IsOpen W ∧ ∀ y ∈ W, ∃ e : OpenPartialHomeomorph Y E, y ∈ e.source ∧ e.source ⊆ W ∧
    (∀ x ∈ e.source, e x = q x) ∧ ContDiffOn ℝ ∞ (u ∘ e.symm) e.target ∧
    ContDiffOn ℝ ∞ (v ∘ e.symm) e.target ∧
    ∀ ξ ∈ e.target, LinearIndependent ℝ ![fderiv ℝ (u ∘ e.symm) ξ, fderiv ℝ (v ∘ e.symm) ξ]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.corner, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Tube.lean:26-28, lib 73afa41051ce.
/-- The corner formed by the half-sheets `{u = 0, v ≥ 0}` and `{v = 0, u ≥ 0}`. -/
def corner {Y : Type*} (u v : Y → ℝ) : Set Y :=
  {x | (u x = 0 ∧ 0 ≤ v x) ∨ (v x = 0 ∧ 0 ≤ u x)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.neg, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Tube.lean:30-50, lib 73afa41051ce.
theorem TubeFunctions.neg {Y : Type*} [TopologicalSpace Y] {q : Y → E} {W : Set Y}
    {u v : Y → ℝ} (h : TubeFunctions q W u v) :
    TubeFunctions q W (fun x => -u x) (fun x => -v x) := by
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨e, hye, hsub, heq, hu, hv, hli⟩ := h.2 y hy
  have hu' : ContDiffOn ℝ ∞ ((fun x => -u x) ∘ e.symm) e.target := by
    simpa [Function.comp_def] using hu.neg
  have hv' : ContDiffOn ℝ ∞ ((fun x => -v x) ∘ e.symm) e.target := by
    simpa [Function.comp_def] using hv.neg
  refine ⟨e, hye, hsub, heq, hu', hv', fun ξ hξ => ?_⟩
  have hdu : fderiv ℝ ((fun x => -u x) ∘ e.symm) ξ = -fderiv ℝ (u ∘ e.symm) ξ := by
    have : ((fun x => -u x) ∘ e.symm) = -(u ∘ e.symm) := rfl
    rw [this, fderiv_neg]
  have hdv : fderiv ℝ ((fun x => -v x) ∘ e.symm) ξ = -fderiv ℝ (v ∘ e.symm) ξ := by
    have : ((fun x => -v x) ∘ e.symm) = -(v ∘ e.symm) := rfl
    rw [this, fderiv_neg]
  rw [hdu, hdv]
  have := (hli ξ hξ).units_smul (fun _ => -1)
  convert this using 1
  ext i
  fin_cases i <;> simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.mono, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Tube.lean:53-71, lib 73afa41051ce.
/-- Tube functions restrict to smaller open sets. -/
theorem TubeFunctions.mono {Y : Type*} [TopologicalSpace Y] {q : Y → E} {W W' : Set Y}
    {u v : Y → ℝ} (h : TubeFunctions q W u v) (hW' : IsOpen W') (hsub : W' ⊆ W) :
    TubeFunctions q W' u v := by
  refine ⟨hW', fun y hy => ?_⟩
  obtain ⟨e, hye, hsrc, heq, hu, hv, hli⟩ := h.2 y (hsub hy)
  let e' := e.restrOpen W' hW'
  have hsrc' : e'.source = e.source ∩ W' := by simp [e']
  have htgt : e'.target ⊆ e.target := by
    intro ξ hξ
    simp only [e', OpenPartialHomeomorph.restrOpen_toPartialEquiv,
      PartialEquiv.restr_target] at hξ
    exact hξ.1
  refine ⟨e', by rw [hsrc']; exact ⟨hye, hy⟩, by rw [hsrc']; exact inter_subset_right,
    fun x hx => heq x (by rw [hsrc'] at hx; exact hx.1), ?_, ?_, ?_⟩
  · exact hu.mono htgt
  · exact hv.mono htgt
  · intro ξ hξ
    exact hli ξ (htgt hξ)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
