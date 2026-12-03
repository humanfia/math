-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CanonicalNear.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalPruning

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CanonicalNear.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

namespace CanonicalPencils

/-- A physical parameter cell of width δ meets at most 35 canonical cells
with transverse width δ and slope width R>=δ. This comparison is global
on the line population and does not require a common incidence pin. -/
theorem physical_cell_fragmentation {δ R : ℝ} {q : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hδR : δ ≤ R) (hq : |q 0| ≤ 1)
    (L : Finset Plane) (c : ℤ × ℤ) :
    (((L.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ l = c)).image
      (canonicalCell δ R q)).card) ≤ 35 := by
  classical
  let V := L.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ l = c)
  by_cases hV : V.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hV
    let j₀ := canonicalCell δ R q l₀
    have hsub : V.image (canonicalCell δ R q) ⊆
        Icc (j₀.1 - 2) (j₀.1 + 2) ×ˢ Icc (j₀.2 - 3) (j₀.2 + 3) := by
      intro j hj
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
      have heq : Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ l =
          Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ l₀ :=
        (mem_filter.mp hl).2.trans (mem_filter.mp hl₀).2.symm
      have h0 : |l 0 - l₀ 0| < δ :=
        Submission.Obl.br3_rw_critical_endpoint.Boot.abs_sub_lt_of_floor_div_eq hδ
          (congrArg Prod.fst heq)
      have h1 : |l 1 - l₀ 1| < δ :=
        Submission.Obl.br3_rw_critical_endpoint.Boot.abs_sub_lt_of_floor_div_eq hδ
          (congrArg Prod.snd heq)
      have hlocal : |localIntercept q l - localIntercept q l₀| ≤ 2 * δ := by
        have he : localIntercept q l - localIntercept q l₀ =
            (l 1 - l₀ 1) + (l 0 - l₀ 0) * q 0 := by dsimp [localIntercept]; ring
        rw [he]
        calc _ ≤ |l 1 - l₀ 1| + |(l 0 - l₀ 0) * q 0| := abs_add_le _ _
          _ ≤ δ + δ := add_le_add h1.le (by
            rw [abs_mul]
            exact (mul_le_mul h0.le hq (abs_nonneg _) hδ.le).trans_eq (mul_one _))
          _ = _ := by ring
      have ha : |(canonicalCell δ R q l).1 - j₀.1| ≤ 2 :=
        Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error (N := 1) hR
          (by simpa using h0.le.trans hδR)
      have hb : |(canonicalCell δ R q l).2 - j₀.2| ≤ 3 :=
        Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error (N := 2) hδ hlocal
      rw [mem_product, mem_Icc, mem_Icc]
      obtain ⟨haL, haU⟩ := abs_le.mp ha
      obtain ⟨hbL, hbU⟩ := abs_le.mp hb
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hleft : (Icc (j₀.1 - 2) (j₀.1 + 2)).card = 5 := by rw [Int.card_Icc]; omega
    have hright : (Icc (j₀.2 - 3) (j₀.2 + 3)).card = 7 := by rw [Int.card_Icc]; omega
    have hc := card_le_card hsub
    simpa only [card_product, hleft, hright] using hc
  · have he := not_nonempty_iff_eq_empty.mp hV
    change (V.image (canonicalCell δ R q)).card ≤ 35
    simp only [he, image_empty, card_empty]
    omega

/-- Canonical degree control bounds the population of each physical
coarse tube in the SAME spatial source cell. Fine lines are kept with
their original pins, so this is a near-cloud bound for the actual graph. -/
theorem physical_support_of_canonical_degrees {δ R H : ℝ} {q : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hδR : δ ≤ R) (hq : |q 0| ≤ 1) (hH : 0 ≤ H)
    (P : Finset Plane) (W : Plane → Finset Plane)
    (hdegree : ∀ j : ℤ × ℤ,
      ((P.filter (fun x => j ∈ (W x).image (canonicalCell δ R q))).card : ℝ) ≤ H)
    (c : ℤ × ℤ) :
    ((P.filter (fun x => c ∈ (W x).image
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ))).card : ℝ) ≤ 35 * H := by
  classical
  let C := (((P.biUnion W).filter
    (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ l = c)).image (canonicalCell δ R q))
  let users := fun j => P.filter (fun x => j ∈ (W x).image (canonicalCell δ R q))
  have hcard : C.card ≤ 35 := physical_cell_fragmentation hδ hR hδR hq (P.biUnion W) c
  have hsub : P.filter (fun x => c ∈ (W x).image
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ)) ⊆ C.biUnion users := by
    intro x hx
    obtain ⟨hxP, l, hlW, hlc⟩ :=
      (show x ∈ P ∧ ∃ l ∈ W x, Submission.Obl.br3_rw_critical_endpoint.Boot.cell δ l = c from by
        simpa only [mem_filter, mem_image] using hx)
    refine mem_biUnion.mpr ⟨canonicalCell δ R q l, ?_, ?_⟩
    · exact mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hxP, hlW⟩, hlc⟩, rfl⟩
    · exact mem_filter.mpr ⟨hxP, mem_image_of_mem _ hlW⟩
  calc
    _ ≤ ((C.biUnion users).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ j ∈ C, ((users j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j ∈ C, H := sum_le_sum (fun j _ => hdegree j)
    _ = H * C.card := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ H * 35 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hH
    _ = _ := by ring

end CanonicalPencils
end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
