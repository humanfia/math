import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Continuous
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Overlap
import Submission.Obl.br3_continuous_normal_strip_l2.Rectangle

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory Set

def averagingSquare (U : Plane →ₗᵢ[ℝ] Plane) (P : Plane) (δ : ℝ) : Set Plane :=
  {x | Rectangle U P (δ / 2) (δ / 2) x}

theorem measurableSet_averagingSquare (U : Plane →ₗᵢ[ℝ] Plane) (P : Plane) (δ : ℝ) :
    MeasurableSet (averagingSquare U P δ) := measurableSet_rectangle _ _ _ _

theorem volume_real_rectangle (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane)
    {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    (volume {x | Rectangle U X s d x}).toReal = 4 * s * d := by
  have h := br3_continuous_normal_strip_l2.rectangle_integral_coordinates U X s d (fun _ => 1)
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h
  change (volume {x | Rectangle U X s d x}).toReal = _ at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ s - -s),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ d - -d)]
  ring

theorem volume_real_averagingSquare (U : Plane →ₗᵢ[ℝ] Plane) (P : Plane)
    {δ : ℝ} (hδ : 0 ≤ δ) : (volume (averagingSquare U P δ)).toReal = δ ^ 2 := by
  change (volume {x | Rectangle U P (δ / 2) (δ / 2) x}).toReal = _
  rw [volume_real_rectangle U P (by positivity) (by positivity)]
  ring

theorem norm_sub_le_of_mem_averagingSquare (U : Plane →ₗᵢ[ℝ] Plane) (P x : Plane)
    {δ : ℝ} (hδ : 0 ≤ δ) (hx : x ∈ averagingSquare U P δ) : ‖x - P‖ ≤ δ := by
  convert norm_sub_le_of_cell U P x (by positivity : 0 ≤ δ / 2) hx using 1 <;> ring

theorem averagingSquare_subset (U : Plane →ₗᵢ[ℝ] Plane) (X P : Plane)
    {s δ : ℝ} (hδ : 0 ≤ δ) (hδs : δ ≤ s) (hP : Rectangle U X s δ P) :
    averagingSquare U P δ ⊆ {x | Rectangle U X (2 * s) (2 * δ) x} := by
  intro x hx
  have hq (j : Fin 2) : (U (x - X)) j = (U (x - P)) j + (U (P - X)) j := by
    rw [show x - X = (x - P) + (P - X) by abel, map_add]
    rfl
  have h0 : |(U (x - X)) 0| ≤ δ / 2 + s := by
    rw [hq]
    exact (abs_add_le _ _).trans (add_le_add hx.1 hP.1)
  have h1 : |(U (x - X)) 1| ≤ δ / 2 + δ := by
    rw [hq]
    exact (abs_add_le _ _).trans (add_le_add hx.2 hP.2)
  exact ⟨by linarith, by linarith⟩

theorem averagingSquares_overlap_le {m J : ℕ} (U : Plane →ₗᵢ[ℝ] Plane)
    (W P : Fin m → Plane) (χ : Fin m → Fin J)
    {ρ δ R : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (V : Plane)
    (hsep : ∀ i j, i ≠ j → χ i = χ j →
      ρ ≤ ‖W i - W j‖ ∨ δ ≤ ‖P i - P j‖)
    (hW : ∀ i, ‖W i - V‖ ≤ R * ρ) (x : Plane) :
    (∑ i, (averagingSquare U (P i) δ).indicator (fun _ => (1 : ℝ)) x) ≤
      J * ((8 * R + 2) ^ 2 * 18 ^ 2) := by
  apply site_boxes_overlap_le (fun i => averagingSquare U (P i) δ) id W P χ
    hρ hδ hR V hsep hW ?_ x
  intro i y hy
  rw [norm_sub_rev]
  exact (norm_sub_le_of_mem_averagingSquare U (P i) y hδ.le hy).trans (by linarith)

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
