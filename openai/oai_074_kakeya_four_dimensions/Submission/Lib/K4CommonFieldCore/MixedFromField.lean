/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/MixedFromField.lean. -/
import Submission.Lib.K4CommonFieldCore.LongLineMixed
import Submission.Lib.K4CommonFieldCore.GridGeometry

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

theorem grid_velocity_transverse {u w v v₀ A r : ℝ} (huv : u ≠ w)
    (hA : 0 < A) (_hr : 0 < r) (hu : |u| ≤ A) (hw : |w| ≤ A)
    (hfar₀ : r ≤ |v-(u+v₀)|) (hfar₁ : r ≤ |v-(w+v₀)|) :
    r/(2*A) ≤ |(v-v₀-w)/(u-w)| ∧ r/(2*A) ≤ |(u-(v-v₀))/(u-w)| := by
  have hden : 0 < |u-w| := abs_pos.mpr (sub_ne_zero.mpr huv)
  have hdenB : |u-w| ≤ 2*A := (abs_sub _ _).trans (by linarith)
  have hquot (a : ℝ) (ha : r ≤ |a|) : r/(2*A) ≤ |a/(u-w)| := by
    rw [abs_div]
    calc r/(2*A) ≤ |a|/(2*A) := div_le_div_of_nonneg_right ha (by positivity)
      _ ≤ |a|/|u-w| := div_le_div_of_nonneg_left (abs_nonneg _) hden hdenB
  constructor
  · apply hquot
    convert hfar₁ using 1
    congr 1
    ring
  · apply hquot
    rw [abs_sub_comm u (v-v₀)]
    convert hfar₀ using 1
    congr 1
    ring

/-- The actual common field and original local affine menus control the
mixed coefficient after excluding the two grid directions. -/
theorem mixed_coefficient_bound_from_field_fit {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ))
    (b v : α → ℝ) (v₀ : ℝ) (f : α × ℝ → ℝ)
    (G : Set (α × ℝ)) (hG : MeasurableSet G) (β : Fin 4 → ℝ)
    (menu : α → Finset (Fin 3 → ℝ)) {u w A r C m L E₀ E₁ : ℝ}
    (huv : u ≠ w) (hA : 0 < A) (hr : 0 < r) (hC : 0 < C) (hm : 0 < m)
    (hL : 1 ≤ L) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hu : |u| ≤ A) (hw : |w| ≤ A)
    (hdom : μ ≤ ENNReal.ofReal C • (ν.prod volume)) (hmass : ENNReal.ofReal m ≤ μ G)
    (htime : ∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1)
    (hfar₀ : ∀ p ∈ G, r ≤ |v p.1-(u+v₀)|)
    (hfar₁ : ∀ p ∈ G, r ≤ |v p.1-(w+v₀)|)
    (hfield : ∀ p ∈ G,
      |f p-bilinearValue β (gridX u w p.2 (b p.1+p.2*(v p.1-v₀)))
        (gridY u w p.2 (b p.1+p.2*(v p.1-v₀)))| ≤ E₀)
    (hcard : ∀ l, ((menu l).card : ℝ) ≤ L)
    (hfit : ∀ p ∈ G, ∃ a ∈ menu p.1, |f p-a 0-a 1*p.2| ≤ E₁) :
    |β 3| ≤ 8*((24/(m/(C*L)))^2*(E₀+E₁))/(r/(2*A))^2 := by
  classical
  let menus (l : α) := (menu l).image (fun a => (a 0,a 1))
  have hmenus (l : α) : ((menus l).card : ℝ) ≤ L :=
    (Nat.cast_le.mpr Finset.card_image_le).trans (hcard l)
  have htrans (p : α × ℝ) (hp : p ∈ G) :=
    grid_velocity_transverse huv hA hr hu hw (hfar₀ p hp) (hfar₁ p hp)
  apply mixed_coefficient_bound_of_original_mass ν μ G hG β
    (fun l => b l/(u-w)) (fun l => -b l/(u-w))
    (fun l => (v l-v₀-w)/(u-w)) (fun l => (u-(v l-v₀))/(u-w)) menus
    hC hm (add_nonneg hE₀ hE₁) (div_pos hr (by positivity)) hL hdom hmass htime
    (fun p hp => (htrans p hp).1) (fun p hp => (htrans p hp).2) hmenus
  intro p hp
  obtain ⟨a,ha,hfit⟩ := hfit p hp
  refine ⟨(a 0,a 1),Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
  have hcoords := grid_trajectory u w (b p.1) (v p.1-v₀) p.2
  rw [← hcoords.1,← hcoords.2]
  calc _ ≤ |bilinearValue β (gridX u w p.2 (b p.1+p.2*(v p.1-v₀)))
        (gridY u w p.2 (b p.1+p.2*(v p.1-v₀)))-f p|+
      |f p-(a 0+a 1*p.2)| := abs_sub_le _ _ _
    _ ≤ E₀+E₁ := add_le_add (by simpa only [abs_sub_comm] using hfield p hp)
      (by simpa only [sub_sub] using hfit)

end Submission.Lib.K4CommonFieldCore
