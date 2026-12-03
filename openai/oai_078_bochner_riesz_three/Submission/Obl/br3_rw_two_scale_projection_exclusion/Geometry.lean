import Submission.Obl.br3_weighted_graph_separation.Grid
import Submission.Obl.br3_isotropic_grid_projections.Counting

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset
open Submission.Obl.br3_weighted_graph_separation
  (Plane pointCell scalarCell scalarCell_close)

/-- The projection grid used throughout the frozen exclusion. -/
noncomputable def projectionBin (ρ a : ℝ) (x : Plane) : ℤ :=
  ⌊(x 1 - a * x 0) / ρ⌋

/-- A scalar diameter bound controls the number of floor bins. -/
theorem floor_image_card_of_diameter {X : Type*} (S : Finset X) (f : X → ℝ)
    {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ R) :
    ((S.image (fun x => ⌊f x⌋)).card : ℝ) ≤ 2 * R + 5 := by
  classical
  let c : ℤ → Fin 1 → ℤ := fun z _ => z
  have hc : Function.Injective c := fun i j h => congrFun h 0
  have hh := Submission.Obl.br3_isotropic_grid_projections.integer_diameter_card
    ((S.image (fun x => ⌊f x⌋)).image c) (by linarith : 0 ≤ R + 1) ?_
  · have hh' : ((S.image (fun x => ⌊f x⌋)).card : ℝ) ≤ 2 * (R + 1) + 3 := by
      simpa only [card_image_of_injective _ hc, pow_one] using hh
    linarith
  · intro u hu v hv j
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
    exact Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le
      (hdiam x hx y hy)

/-- A coordinate cell meets only a bounded number of projection strips. -/
theorem projection_bins_in_cell (S : Finset Plane) {r a : ℝ}
    (hr : 0 < r) (ha : |a| ≤ 1) (i : Fin 2 → ℤ) :
    ((((S.filter (fun x => pointCell r x = i)).image (projectionBin r a)).card : ℝ)) ≤ 9 := by
  classical
  have hh := floor_image_card_of_diameter (S.filter (fun x => pointCell r x = i))
    (fun x => (x 1 - a * x 0) / r) (R := 2) (by norm_num) ?_
  · change (((S.filter (fun x => pointCell r x = i)).image
      (fun x => ⌊(x 1 - a * x 0) / r⌋)).card : ℝ) ≤ 9
    norm_num at hh
    exact_mod_cast hh
  · intro x hx y hy
    have hcell : pointCell r x = pointCell r y :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have h0 := (scalarCell_close hr (congrFun hcell 0)).le
    have h1 := (scalarCell_close hr (congrFun hcell 1)).le
    have hproj : |(x 1 - a * x 0) - (y 1 - a * y 0)| ≤ 2 * r := by
      calc
        _ = |(x 1 - y 1) - a * (x 0 - y 0)| := by congr 1; ring
        _ ≤ |x 1 - y 1| + |a * (x 0 - y 0)| := abs_sub _ _
        _ = |x 1 - y 1| + |a| * |x 0 - y 0| := by rw [abs_mul]
        _ ≤ r + 1 * r := add_le_add h1 (mul_le_mul ha h0 (abs_nonneg _) (by norm_num))
        _ = 2 * r := by ring
    rw [← sub_div, abs_div, abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr hproj

/-- Nearby ordered directions move a point by at most one coarse strip. -/
theorem projectionBin_nearby {r a a₀ : ℝ} {x : Plane}
    (hr : 0 < r) (ha : a ≤ a₀) (hclose : a₀ - a ≤ r)
    (hx : x 0 ∈ Set.Icc (0 : ℝ) 1) :
    projectionBin r a x = projectionBin r a₀ x ∨
      projectionBin r a x = projectionBin r a₀ x + 1 := by
  have hdiff : 0 ≤ (a₀ - a) * x 0 ∧ (a₀ - a) * x 0 ≤ r := by
    refine ⟨mul_nonneg (sub_nonneg.mpr ha) hx.1, ?_⟩
    exact (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ha)).trans
      (by simpa only [mul_one] using hclose)
  have hmono : projectionBin r a₀ x ≤ projectionBin r a x := by
    apply Int.floor_mono
    apply (div_le_div_iff_of_pos_right hr).mpr
    nlinarith [hdiff.1]
  have hupper : projectionBin r a x < projectionBin r a₀ x + 2 := by
    apply Int.floor_lt.mpr
    have hh := Int.lt_floor_add_one ((x 1 - a₀ * x 0) / r)
    have hquot : (x 1 - a * x 0) / r ≤ (x 1 - a₀ * x 0) / r + 1 := by
      apply (div_le_iff₀ hr).mpr
      have hbase : (x 1 - a₀ * x 0) / r * r = x 1 - a₀ * x 0 :=
        div_mul_cancel₀ _ hr.ne'
      nlinarith [hdiff.2]
    change (x 1 - a * x 0) / r < ((projectionBin r a₀ x + 2 : ℤ) : ℝ)
    dsimp only [projectionBin]
    push_cast
    linarith
  omega

end Submission.Obl.br3_rw_two_scale_projection_exclusion
