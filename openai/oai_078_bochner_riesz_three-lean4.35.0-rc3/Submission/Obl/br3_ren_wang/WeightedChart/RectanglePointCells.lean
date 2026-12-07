-- Adapted from this LOT tree, o088/x0331, commit 73f692ec.
-- Source: Submission/Obl/br3_rw_pointwise_abc_recurrence/RectanglePointCells.lean.
-- Own strip-count geometry of x0331. Existing provenance is retained.
-- Widened here to slopes of absolute value at most 2, as used by canonical tube anchors.
import Submission.Obl.br3_ren_wang.WeightedChart.RectangleWindowTags
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Geometry
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsFinite
import Submission.Lib.BR3TwoSided.Cells

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang
namespace WindowRectangles

open scoped BigOperators Classical
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A thin sloping rectangle meets only a linear number of spatial grid
cells. The bound counts the entire original point set, with no separation
or probability assumptions. -/
theorem point_cells_in_strip {r R A a b u : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hA : 0 ≤ A) (ha : |a| ≤ 2) (S : Finset Plane)
    (hS : ∀ x ∈ S, |x 0 - u| ≤ R ∧ |x 1 - a * x 0 - b| ≤ A * r) :
    (((S.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell r)).card : ℝ)) ≤
      9 * (4 * A + 9) * (R / r) := by
  have hR : 0 < R := hr.trans_le hrR
  let cx := fun x : Plane => ⌊x 0 / r⌋
  let cy := fun x : Plane => ⌊x 1 / r⌋
  have hfiber (i : ℤ) :
      (((S.filter (fun x => cx x = i)).image
        (Submission.Obl.br3_rw_critical_endpoint.Boot.cell r)).card : ℝ) ≤ 4 * A + 9 := by
    let F := S.filter (fun x => cx x = i)
    have hdiam : ∀ x ∈ F, ∀ y ∈ F, |x 1 / r - y 1 / r| ≤ 2 + 2 * A := by
      intro x hx y hy
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hgrid : ⌊x 0 / r⌋ = ⌊y 0 / r⌋ :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      have hclose := (Submission.Lib.BR3TwoSided.Cells.abs_sub_lt_of_floor_div_eq hr hgrid).le
      have hprod : |a * (x 0 - y 0)| ≤ 2 * r := by
        rw [abs_mul]
        exact mul_le_mul ha hclose (abs_nonneg _) (by norm_num)
      have hnum : |x 1 - y 1| ≤ (2 + 2 * A) * r := by
        calc
          _ = |(x 1 - a * x 0 - b) + a * (x 0 - y 0) - (y 1 - a * y 0 - b)| := by
            congr 1; ring
          _ ≤ |x 1 - a * x 0 - b| + |a * (x 0 - y 0)| + |y 1 - a * y 0 - b| := by
            simpa only [sub_eq_add_neg, abs_neg] using
              (abs_add_le ((x 1 - a * x 0 - b) + a * (x 0 - y 0)) (-(y 1 - a * y 0 - b))).trans
                (add_le_add (abs_add_le (x 1 - a * x 0 - b) (a * (x 0 - y 0))) le_rfl)
          _ ≤ (2 + 2 * A) * r := by nlinarith only [(hS x hxS).2, (hS y hyS).2, hprod]
      rw [← sub_div, abs_div, abs_of_pos hr]
      exact (div_le_iff₀ hr).mpr hnum
    have hvertical := Submission.Obl.br3_rw_two_scale_projection_exclusion.floor_image_card_of_diameter
      F (fun x => x 1 / r) (show 0 ≤ 2 + 2 * A by linarith only [hA]) hdiam
    have hmap : F.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell r) =
        (F.image cy).image (fun j => (i, j)) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro x hx
      exact Prod.ext (Finset.mem_filter.mp hx).2 rfl
    change ((F.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell r)).card : ℝ) ≤ _
    rw [hmap]
    have hh : (((F.image cy).image (fun j => (i, j))).card : ℝ) ≤ (F.image cy).card :=
      Nat.cast_le.mpr Finset.card_image_le
    dsimp only [cy] at hh
    linarith only [hh, hvertical]
  have hhorizontal := Submission.Obl.br3_rw_two_scale_projection_exclusion.floor_image_card_of_diameter
    S (fun x => x 0 / r) (show 0 ≤ 2 * R / r by positivity) (by
      intro x hx y hy
      have hnum : |x 0 - y 0| ≤ 2 * R := by
        calc
          _ ≤ |x 0 - u| + |u - y 0| := abs_sub_le _ _ _
          _ ≤ 2 * R := by rw [abs_sub_comm u]; linarith only [(hS x hx).1, (hS y hy).1]
      rw [← sub_div, abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right hnum hr.le)
  have hcount := Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
    S (Submission.Obl.br3_rw_critical_endpoint.Boot.cell r) cx hfiber
  have hratio : 1 ≤ R / r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hrR)
  have hbound : (4 * A + 9) * ((S.image cx).card : ℝ) ≤
      (4 * A + 9) * (4 * R / r + 5) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [cx]
    simp only [mul_div_assoc] at hhorizontal ⊢
    linarith only [hhorizontal]
  have hlast : (4 * A + 9) * (4 * R / r + 5) ≤ 9 * (4 * A + 9) * (R / r) := by
    have hh := mul_le_mul_of_nonneg_left
      (show 4 * R / r + 5 ≤ 9 * (R / r) by
        simp only [mul_div_assoc]
        linarith only [hratio])
      (show 0 ≤ 4 * A + 9 by positivity)
    nlinarith only [hh]
  exact hcount.trans (hbound.trans hlast)

/-- The same geometric ambiguity bound holds under EVERY probability law
on the original atoms, including arbitrary retained profile classes. -/
theorem conditional_point_grid_entropy_in_strip
    {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (x : Ω → Plane) (query : Ω → Q) (a b u : Q → ℝ)
    {r R A : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A)
    (hgeom : ∀ ω, 0 < p ω → |a (query ω)| ≤ 2 ∧ |x ω 0 - u (query ω)| ≤ R ∧
      |x ω 1 - a (query ω) * x ω 0 - b (query ω)| ≤ A * r) :
    Obs.condEnt p (fun ω => Submission.Obl.br3_rw_critical_endpoint.Boot.cell r (x ω)) query ≤
      Real.log (9 * (4 * A + 9) * (R / r)) := by
  have hh := Obs.condEnt_le_log_of_card hp
    (fun ω => Submission.Obl.br3_rw_critical_endpoint.Boot.cell r (x ω)) query
    (N := 9 * (4 * A + 9) * (R / r)) (by
      intro ω hω
      let E := Finset.univ.filter (fun v => 0 < p v ∧ query v = query ω)
      let S := E.image x
      have hS : ∀ y ∈ S, |y 0 - u (query ω)| ≤ R ∧
          |y 1 - a (query ω) * y 0 - b (query ω)| ≤ A * r := by
        intro y hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have hv' := (Finset.mem_filter.mp hv).2
        simpa only [hv'.2] using (hgeom v hv'.1).2
      have hcount := point_cells_in_strip hr hrR hA (hgeom ω hω).1 S hS
      simpa only [S, E, Finset.image_image, Function.comp_def] using hcount)
  simpa only [hprob, one_mul, mul_one] using hh

end WindowRectangles
end Submission.Obl.br3_ren_wang
