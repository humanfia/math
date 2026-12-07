/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/CanonicalCells.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_critical_endpoint.Cells
import Submission.Lib.BR3PacketFinite.Prediction

/-!
# The canonical grid for local point rescaling

The slope mesh is `R`, the incident width is `δ`, and `δ = R*r`.
The new intercept is the intercept at the spatial cell origin `q`.
A source fiber is incident to a point `x` with `|x₀-q₀| ≤ r`.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane residual)

/-- Intercept measured at the origin of the spatial cell. -/
def localIntercept (q l : Plane) : ℝ := l 1 + l 0 * q 0 - q 1

/-- The anisotropic parameter cells used before local rescaling. -/
noncomputable def canonicalCell (δ R : ℝ) (q l : Plane) : ℤ × ℤ :=
  (⌊l 0 / R⌋, ⌊localIntercept q l / δ⌋)

/-- Incidence makes the sheared intercept vary by at most `3δ` inside
one slope bin. No population regularity under shear is assumed. -/
theorem localIntercept_close_of_slope_bin {δ R r : ℝ} {q x l l' : Plane}
    (hR : 0 < R) (_hr : 0 ≤ r) (hscale : R * r = δ)
    (hx : |q 0 - x 0| ≤ r)
    (hl : |residual x l| ≤ δ) (hl' : |residual x l'| ≤ δ)
    (hslope : ⌊l 0 / R⌋ = ⌊l' 0 / R⌋) :
    |localIntercept q l - localIntercept q l'| ≤ 3 * δ := by
  have hdiff := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_sub_lt_of_floor_div_eq hR hslope
  have hid : localIntercept q l - localIntercept q l' =
      (l 0 - l' 0) * (q 0 - x 0) - (residual x l - residual x l') := by
    simp only [localIntercept, Submission.Lib.BR3Incidence.residual]
    ring
  rw [hid]
  calc
    _ ≤ |(l 0 - l' 0) * (q 0 - x 0)| + |residual x l - residual x l'| := abs_sub _ _
    _ ≤ R * r + (δ + δ) :=
      add_le_add (by rw [abs_mul]; exact mul_le_mul hdiff.le hx (abs_nonneg _) hR.le)
        ((abs_sub _ _).trans (add_le_add hl hl'))
    _ = 3 * δ := by rw [hscale]; ring

/-- One original parameter square can meet at most seven canonical
intercept indices, as measured relative to any occupied canonical cell. -/
theorem canonical_index_close_of_original_cell {δ R r : ℝ} {q x l l' : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hscale : R * r = δ)
    (hx : |q 0 - x 0| ≤ r)
    (hl : |residual x l| ≤ δ) (hl' : |residual x l'| ≤ δ)
    (hcell : Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l =
      Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l') :
    (canonicalCell δ R q l).1 = (canonicalCell δ R q l').1 ∧
      |(canonicalCell δ R q l).2 - (canonicalCell δ R q l').2| ≤ 3 := by
  have hslope := congrArg Prod.fst hcell
  change ⌊l 0 / R⌋ = ⌊l' 0 / R⌋ at hslope
  refine ⟨hslope, ?_⟩
  change |⌊localIntercept q l / δ⌋ - ⌊localIntercept q l' / δ⌋| ≤ 3
  have hclose := localIntercept_close_of_slope_bin hR hr hscale hx hl hl' hslope
  by_contra hn
  have hfar : 4 ≤ |⌊localIntercept q l / δ⌋ - ⌊localIntercept q l' / δ⌋| := by omega
  have h := Submission.Obl.br3_rw_critical_endpoint.Boot.far_of_floor_far hδ hfar
  linarith

/-- Equal canonical cells have bounded overlap with the original grid,
provided the spatial origin is bounded and `r ≤ 1`. -/
theorem original_index_close_of_canonical_cell {δ R : ℝ} {q l l' : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hδR : δ ≤ R) (hq : |q 0| ≤ 1)
    (hcell : canonicalCell δ R q l = canonicalCell δ R q l') :
    (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l).1 =
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l').1 ∧
      |(Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l).2 -
        (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l').2| ≤ 3 := by
  have hslope := congrArg Prod.fst hcell
  have hinter := congrArg Prod.snd hcell
  change ⌊l 0 / R⌋ = ⌊l' 0 / R⌋ at hslope
  change ⌊localIntercept q l / δ⌋ = ⌊localIntercept q l' / δ⌋ at hinter
  refine ⟨hslope, ?_⟩
  have ha := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_sub_lt_of_floor_div_eq hR hslope
  have hb := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_sub_lt_of_floor_div_eq hδ hinter
  have hid : l 1 - l' 1 =
      (localIntercept q l - localIntercept q l') - (l 0 - l' 0) * q 0 := by
    simp only [localIntercept]; ring
  have hb' : |l 1 - l' 1| ≤ 2 * R := by
    rw [hid]
    calc
      _ ≤ |localIntercept q l - localIntercept q l'| + |(l 0 - l' 0) * q 0| := abs_sub _ _
      _ ≤ δ + R := add_le_add hb.le (by
        rw [abs_mul]
        exact (mul_le_mul ha.le hq (abs_nonneg _) hR.le).trans_eq (mul_one _))
      _ ≤ 2 * R := by linarith
  exact Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error (N := 2) hR hb'

/-- A finite collection of integer pairs whose first coordinate is fixed
and whose second is within three of a reference has at most seven elements. -/
theorem card_pairs_of_index_close {S : Finset (ℤ × ℤ)} {a : ℤ × ℤ}
    (h : ∀ b ∈ S, b.1 = a.1 ∧ |b.2 - a.2| ≤ 3) : S.card ≤ 7 := by
  classical
  have hsub : S ⊆ ({a.1} : Finset ℤ) ×ˢ Finset.Icc (a.2 - 3) (a.2 + 3) := by
    intro b hb
    obtain ⟨hfst, hsnd⟩ := h b hb
    have hb' := abs_le.mp hsnd
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    exact ⟨hfst, by omega, by omega⟩
  have hcard := Finset.card_le_card hsub
  have hc : (({a.1} : Finset ℤ) ×ˢ Finset.Icc (a.2 - 3) (a.2 + 3)).card = 7 := by
    rw [Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    omega
  rwa [hc] at hcard

/-- Each original cell in an incident source fiber splits into at most
seven canonical cells. -/
theorem original_cell_fragmentation {δ R r : ℝ} {q x : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (hscale : R * r = δ)
    (hx : |q 0 - x 0| ≤ r) (T : Finset Plane)
    (hT : ∀ l ∈ T, |residual x l| ≤ δ) (c : ℤ × ℤ) :
    (((T.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).image
      (canonicalCell δ R q)).card) ≤ 7 := by
  classical
  by_cases hempty : (T.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).Nonempty
  · obtain ⟨l₀, hl₀⟩ := hempty
    obtain ⟨hl₀T, hl₀c⟩ := Finset.mem_filter.mp hl₀
    apply card_pairs_of_index_close (a := canonicalCell δ R q l₀)
    intro b hb
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hlT, hlc⟩ := Finset.mem_filter.mp hl
    exact canonical_index_close_of_original_cell hδ hR hr hscale hx
      (hT l hlT) (hT l₀ hl₀T) (hlc.trans hl₀c.symm)
  · have he : T.filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hempty
    simp only [he, Finset.image_empty, Finset.card_empty]
    omega

/-- Each canonical cell meets at most seven original parameter squares. -/
theorem canonical_cell_reverse_fragmentation {δ R : ℝ} {q : Plane}
    (hδ : 0 < δ) (hR : 0 < R) (hδR : δ ≤ R) (hq : |q 0| ≤ 1)
    (T : Finset Plane) (c : ℤ × ℤ) :
    (((T.filter (fun l => canonicalCell δ R q l = c)).image
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card) ≤ 7 := by
  classical
  by_cases hempty : (T.filter (fun l => canonicalCell δ R q l = c)).Nonempty
  · obtain ⟨l₀, hl₀⟩ := hempty
    obtain ⟨hl₀T, hl₀c⟩ := Finset.mem_filter.mp hl₀
    apply card_pairs_of_index_close (a := Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l₀)
    intro b hb
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hlT, hlc⟩ := Finset.mem_filter.mp hl
    exact original_index_close_of_canonical_cell hδ hR hδR hq (hlc.trans hl₀c.symm)
  · have he : T.filter (fun l => canonicalCell δ R q l = c) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hempty
    simp only [he, Finset.image_empty, Finset.card_empty]
    omega

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
