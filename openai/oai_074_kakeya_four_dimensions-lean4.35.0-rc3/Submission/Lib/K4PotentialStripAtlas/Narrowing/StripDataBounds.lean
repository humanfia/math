import Submission.Lib.K4PotentialStripAtlas.FrameAlgebra
/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/Narrowing/StripDataBounds.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripGeometryBudget
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripAtlas

namespace Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory
open Submission.Lib.K4VelocityStrips Submission.Lib.K4XInterface
open Submission.Lib.K4PotentialStripAtlas.FrameAlgebra
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- The chart's actual frame and inverse budget control its dyadic clock.
No exponent depending on an ambient path height is introduced. -/
theorem StripParent.time_scale_le {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)}
    {p : StripParent W T} (h : p.Valid N M D κ depth B E) :
    (2 : ℝ) ^ T ≤ κ * N ^ M := by
  have hInv : frameSize p.frame⁻¹ ≤ N ^ M := by
    have hh := h.2.2.1
    simp only [Finset.sum_add_distrib] at hh
    change frameSize p.frame + frameSize p.frame⁻¹ ≤ N ^ M at hh
    linarith [frameSize_nonneg p.frame]
  have hprod : 1 ≤ frameSize p.frame * frameSize p.frame⁻¹ := by
    have he : p.frame * p.frame⁻¹ = 1 := Matrix.mul_nonsing_inv p.frame (isUnit_iff_ne_zero.mpr h.1)
    have hh := frameSize_mul p.frame p.frame⁻¹
    rw [he] at hh
    have hOne : (1 : ℝ) ≤ frameSize (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      norm_num [frameSize, Fin.sum_univ_two]
    exact hOne.trans hh
  have hh : (1 : ℝ) ≤ (κ / (2 : ℝ) ^ T) * N ^ M :=
    hprod.trans (mul_le_mul h.2.2.2.1 hInv (frameSize_nonneg _) (frameSize_nonneg _ |>.trans h.2.2.2.1))
  have hpow : 0 < (2 : ℝ) ^ T := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpow] at hh
  simpa only [one_mul] using hh

theorem StripParent.start_abs_le_one {W T : ℕ} (p : StripParent W T) :
    |p.start| ≤ 1 := by
  rw [abs_of_nonneg (by dsimp [StripParent.start]; positivity)]
  apply (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ T)).mpr
  exact_mod_cast p.timeIndex.isLt.le

/-- Actual geometric bounds for one refined chart; the only remaining
inputs are numerical budgets on the local strip parameters and bin range. -/
theorem StripRefinement.physical_data_bounds {α : Type} {W T M D : ℕ}
    {N κ depth H H' : ℝ} {B : Fin W → ℝ} {E : Fin W → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)}
    (d : StripRefinement α) (p : α → StripParent W T)
    (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (hH : 1 ≤ H) (hH' : 1 ≤ H')
    (hκ : 0 < κ) (hr : 0 < d.radius)
    (hclock : (2 : ℝ) ^ T ≤ H) (hformat : N ^ M ≤ H)
    (he : ∀ b i, ‖d.tangent b i‖ = 1) (hn : ∀ b i, ‖d.normal b i‖ = 1)
    (hen : ∀ b i, inner ℝ (d.tangent b i) (d.normal b i) = 0)
    (hoffset : ∀ b i, (d.bins : ℝ) * d.radius + 2 * |d.offset b i| ≤ H')
    (a : d.Label) :
    ‖d.center p a‖ + ‖d.velocity p a‖ ≤ 4 * H ^ 2 * H' ∧
    (∑ i : Fin 2, ∑ j : Fin 2, (|d.frame p κ a i j| + |(d.frame p κ a)⁻¹ i j|)) ≤
      N ^ M * (2 * (κ + (1 + (d.normalBudget : ℝ)) * d.radius +
        κ⁻¹ + ((1 + (d.normalBudget : ℝ)) * d.radius)⁻¹)) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, |d.frame p κ a i j|) ≤
      (κ * (2 * (κ + (1 + (d.normalBudget : ℝ)) * d.radius))) / (2 : ℝ) ^ T := by
  have hframe : frameSize (p a.1).frame ≤ N ^ M := by
    have hh := (hold a.1).2.2.1
    simp only [Finset.sum_add_distrib] at hh
    change frameSize (p a.1).frame + frameSize (p a.1).frame⁻¹ ≤ N ^ M at hh
    linarith [frameSize_nonneg (p a.1).frame⁻¹]
  refine ⟨?_, ?_, ?_⟩
  · apply physicalStrip_center_velocity_budget hH hH' (p a.1).start_abs_le_one
      (by simpa only [inv_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ T)] using hclock)
      ((hold a.1).2.1.trans hformat) (hframe.trans hformat) (hn _ _)
    exact (add_le_add (stripBinRange_center_budget hr.le a.2.2.property) le_rfl).trans (hoffset _ _)
  · exact strip_physical_frame_entry_budget hκ (by positivity) hr (he _ _) (hn _ _)
      (hen _ _) (hold a.1).2.2.1
  · exact strip_physical_frame_size_budget hκ (by positivity) hr (he _ _) (hn _ _)
      (hold a.1).2.2.2.1

end

end Submission.Lib.K4PotentialStripAtlas.Narrowing
