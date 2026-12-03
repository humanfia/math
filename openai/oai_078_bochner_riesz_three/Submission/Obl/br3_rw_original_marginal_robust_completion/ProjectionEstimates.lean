import Submission.Obl.br3_rw_original_marginal_robust_completion.BadDirections
import Submission.Obl.br3_rw_original_marginal_robust_completion.CellZoom

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset
open scoped Classical

theorem original_cell_bad_weight_lt {s d a α η r θ τ L : ℝ}
    (H : ProjectionBound s d a α η r) (hr : 0 < r) (hτ : 0 < τ)
    (hbudget : r ^ η ≤ τ * τ) (hL : 2 * L < r ^ (-a + α))
    (hcost : (r * r) ^ (-θ) ≤ r ^ (-η))
    (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
    (hμ : ∀ x ∈ X, 0 ≤ μ x)
    (hω : ∀ k ∈ B, 0 ≤ ω k ∧ |w k| ≤ 1) (hωprob : ∑ k ∈ B, ω k = 1)
    (hpoint : ∀ i z R, r * r ≤ R → R ≤ r →
      ∑ x ∈ X.filter (fun x => cell r x = i ∧ dist x z ≤ R), μ x ≤
        (r * r) ^ (-θ) * (R / r) ^ d *
          (∑ x ∈ X.filter (fun x => cell r x = i), μ x))
    (hslope : ∀ z R, r ≤ R → R ≤ 1 →
      ∑ k ∈ B.filter (fun k => |w k - z| ≤ R), ω k ≤ r ^ (-η) * R ^ s)
    (i : Fin 2 → ℤ) (hM : 0 < ∑ x ∈ X.filter (fun x => cell r x = i), μ x) :
    (∑ k ∈ B.filter (fun k => Bad (X.filter (fun x => cell r x = i)) μ
      (proj (r * r) (w k)) (τ * (∑ x ∈ X.filter (fun x => cell r x = i), μ x)) L),
        ω k) < τ := by
  classical
  let C := X.filter (fun x => cell r x = i)
  let M := ∑ x ∈ C, μ x
  let Y := C.image (cellZoom r i)
  let ν := fun y => μ (cellUnzoom r i y) / M
  have hsupport : ∀ y ∈ Y, 0 ≤ ν y ∧ |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxX, hxi⟩ := mem_filter.mp hx
    have hc := cellZoom_support hr hxi
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ν]
      rw [cellUnzoom_cellZoom hr]
      exact div_nonneg (hμ x hxX) hM.le
    · rw [abs_of_nonneg (hc 0).1]; exact (hc 0).2
    · rw [abs_of_nonneg (hc 1).1]; exact (hc 1).2
  have hprob : ∑ y ∈ Y, ν y = 1 := cellZoom_mass hr hM i C μ rfl
  have hnc : ∀ z R, r ≤ R → R ≤ 1 →
      ∑ y ∈ Y.filter (fun y => dist y z ≤ R), ν y ≤ r ^ (-η) * R ^ d := by
    have hc : ∀ z R, r * r ≤ R → R ≤ r →
        ∑ x ∈ C.filter (fun x => dist x z ≤ R), μ x ≤
          (r * r) ^ (-θ) * (R / r) ^ d * M := by
      intro z R hR hRr
      simpa only [C, M, filter_filter] using hpoint i z R hR hRr
    intro z R hR hR1
    exact (cellZoom_nc hr hM i C μ hc z R hR hR1).trans
      (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg (hr.le.trans hR) _))
  have hb := bad_weight_lt hr hτ hbudget hL Y ν B w ω
    (fun k hk => (hω k hk).1)
    (fun graph m => H Y ν B ω w graph m hsupport hprob hω hωprob hnc hslope)
  have hsub : B.filter (fun k => Bad C μ (proj (r * r) (w k)) (τ * M) L) ⊆
      B.filter (fun k => Bad Y ν (proj r (w k)) τ (2 * L)) := by
    intro k hk
    obtain ⟨hkB, Q, hQ, hm, hcard⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkB, Q.image (cellZoom r i), image_subset_image hQ, ?_, ?_⟩
    · have hmass : (∑ y ∈ Q.image (cellZoom r i), ν y) = (∑ x ∈ Q, μ x) / M := by
        rw [sum_image (fun x _ y _ h => cellZoom_injective hr i h)]
        simp only [ν, cellUnzoom_cellZoom hr, sum_div]
      rw [hmass]
      exact (le_div_iff₀ hM).mpr hm
    · exact (cellZoom_projection_bins hr i (w k) Q).trans_lt
        (mul_lt_mul_of_pos_left hcard (by norm_num))
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun k hk _ => (hω k (mem_filter.mp hk).1).1)).trans_lt hb

end Submission.Obl.br3_rw_original_marginal_robust_completion
