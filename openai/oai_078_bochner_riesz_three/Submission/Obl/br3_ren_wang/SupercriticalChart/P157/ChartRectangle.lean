-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/ChartRectangle.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalNear

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/ChartRectangle.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

namespace CanonicalPencils

/-- On a thin chart rectangle, parameters from one original coarse tube
have their intercepts at the spatial origin in one short interval. The
origin need not belong to the rectangle. -/
theorem localIntercept_cluster_of_rectangle {δ R r v : ℝ} {q x l anchor : Plane}
    (hR : 0 < R) (hr : 0 ≤ r) (hscale : R * r = δ)
    (hx : |x 0 - q 0| ≤ r)
    (hrect : |Submission.Lib.BR3Incidence.residual x anchor - v| ≤ δ)
    (hinc : |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (hslope : ⌊l 0 / R⌋ = (⌊anchor 0 / R⌋ : ℤ)) :
    |localIntercept q l - (localIntercept q anchor + v)| ≤ 3 * δ := by
  have hdiff := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_sub_lt_of_floor_div_eq hR hslope
  have he : localIntercept q l - (localIntercept q anchor + v) =
      (Submission.Lib.BR3Incidence.residual x anchor - v) -
        Submission.Lib.BR3Incidence.residual x l + (l 0 - anchor 0) * (q 0 - x 0) := by
    dsimp [localIntercept, Submission.Lib.BR3Incidence.residual]
    ring
  rw [he]
  calc
    _ ≤ |Submission.Lib.BR3Incidence.residual x anchor - v -
          Submission.Lib.BR3Incidence.residual x l| + |(l 0 - anchor 0) * (q 0 - x 0)| := abs_add_le _ _
    _ ≤ (δ + δ) + R * r := add_le_add ((abs_sub _ _).trans (add_le_add hrect hinc)) (by
      rw [abs_mul]
      exact mul_le_mul hdiff.le (by simpa only [abs_sub_comm] using hx) (abs_nonneg _) hR.le)
    _ = _ := by rw [hscale]; ring

/-- Canonical degree caps give an actual chart-rectangle population cap
inside the SAME original spatial source. Each point is counted with its
own retained pencil, and the coarse tube is an original parameter cell. -/
theorem rectangle_support_of_canonical_degrees {δ R r H v : ℝ} {q anchor : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hscale : R * r = δ) (hH : 0 ≤ H)
    (P : Finset Plane) (W : Plane → Finset Plane)
    (hbox : ∀ x ∈ P, |x 0 - q 0| ≤ r)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (hdegree : ∀ j : ℤ × ℤ,
      ((P.filter (fun x => j ∈ (W x).image (canonicalCell δ R q))).card : ℝ) ≤ H) :
    ((P.filter (fun x => |Submission.Lib.BR3Incidence.residual x anchor - v| ≤ δ ∧
      Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor ∈
        (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R))).card : ℝ) ≤ 9 * H := by
  classical
  let j₀ : ℤ := ⌊(localIntercept q anchor + v) / δ⌋
  let tags : Finset (ℤ × ℤ) :=
    {⌊anchor 0 / R⌋} ×ˢ Icc (j₀ - 4) (j₀ + 4)
  let users := fun j => P.filter (fun x => j ∈ (W x).image (canonicalCell δ R q))
  have htags : tags.card = 9 := by
    dsimp only [tags]
    rw [card_product, card_singleton, one_mul, Int.card_Icc]
    omega
  have hcover : P.filter (fun x => |Submission.Lib.BR3Incidence.residual x anchor - v| ≤ δ ∧
      Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor ∈
        (W x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)) ⊆ tags.biUnion users := by
    intro x hx
    obtain ⟨hxP, hrect, l, hlW, hlcell⟩ :=
      (show x ∈ P ∧ |Submission.Lib.BR3Incidence.residual x anchor - v| ≤ δ ∧
        ∃ l ∈ W x, Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l =
          Submission.Obl.br3_rw_critical_endpoint.Boot.cell R anchor from by
        simpa only [mem_filter, mem_image] using hx)
    have hslope : ⌊l 0 / R⌋ = (⌊anchor 0 / R⌋ : ℤ) := congrArg Prod.fst hlcell
    have hc := localIntercept_cluster_of_rectangle hR hr hscale (hbox x hxP) hrect
      (hinc x hxP l hlW) hslope
    have hj : |(canonicalCell δ R q l).2 - j₀| ≤ 4 :=
      Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error (N := 3) hδ hc
    obtain ⟨hjL, hjU⟩ := abs_le.mp hj
    refine mem_biUnion.mpr ⟨canonicalCell δ R q l, ?_, mem_filter.mpr ⟨hxP, mem_image_of_mem _ hlW⟩⟩
    rw [mem_product, mem_singleton, mem_Icc]
    exact ⟨hslope, by omega, by omega⟩
  calc
    _ ≤ ((tags.biUnion users).card : ℝ) := Nat.cast_le.mpr (card_le_card hcover)
    _ ≤ ∑ j ∈ tags, ((users j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j ∈ tags, H := sum_le_sum (fun j _ => hdegree j)
    _ = _ := by rw [sum_const, nsmul_eq_mul, htags]; ring

end CanonicalPencils
end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
