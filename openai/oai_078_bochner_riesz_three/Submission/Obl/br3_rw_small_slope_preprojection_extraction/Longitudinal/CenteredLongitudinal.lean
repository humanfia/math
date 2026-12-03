/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/CenteredLongitudinal.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CenteredPruning
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LongitudinalCounts
import Submission.Obl.br3_discrete_high_low.Packing

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual plane_dist_le)

/-- A longitudinal interval in a tube meets only a bounded number of
cells of a separated-center partition. Each local line-degree cap is
charged to its actual cell population. -/
theorem longitudinal_count_of_centered_cell_degrees {δ r d C A : ℝ}
    (hr : 0 < r) (hδr : δ ≤ r) (hd : 0 ≤ d) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (P S : Finset Plane) (cell : Plane → Plane) (T W : Plane → Finset Plane)
    (hPnc : Nonconcentrated δ d C P)
    (hsep : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → r ≤ dist q q')
    (hcell : ∀ x ∈ P, cell x ∈ S)
    (houter : ∀ x ∈ P, dist x (cell x) ≤ r)
    (hWT : ∀ x ∈ P, W x ⊆ T x)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (l : Plane) (hl : |l 0| ≤ 1)
    (hdegree : ∀ q ∈ S,
      (((P.filter (fun x => cell x = q)).filter
        (fun x => l ∈ W x)).card : ℝ) ≤
          A * (P.filter (fun x => cell x = q)).card)
    (z : ℝ) :
    ((P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ r)).card : ℝ) ≤
      2500 * A * C * r ^ d * P.card := by
  classical
  let V := P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ r)
  let c : Plane := !₂[z, l 0 * z + l 1]
  have hVP : V ⊆ P := Finset.filter_subset _ _
  have hball : ∀ x ∈ V, dist x c ≤ 4 * r := by
    intro x hx
    obtain ⟨hxP, hlW, hxz⟩ := Finset.mem_filter.mp hx
    have hres := hinc x hxP l (hWT x hxP hlW)
    have hheight : |x 1 - (l 0 * z + l 1)| ≤ 2 * r := by
      calc
        _ = |residual x l + l 0 * (x 0 - z)| := by
          congr 1
          dsimp [Submission.Lib.BR3Incidence.residual]
          ring
        _ ≤ |residual x l| + |l 0 * (x 0 - z)| := abs_add_le _ _
        _ ≤ δ + 1 * r := by
          rw [abs_mul]
          exact add_le_add hres (mul_le_mul hl hxz (abs_nonneg _) (by norm_num))
        _ ≤ 2 * r := by linarith
    have hh := plane_dist_le x c
    have hc0 : c 0 = z := by simp [c]
    have hc1 : c 1 = l 0 * z + l 1 := by simp [c]
    rw [hc0, hc1] at hh
    linarith
  have hcenters : V.image cell ⊆ S.filter (fun q => dist q c ≤ 5 * r) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_filter.mpr ⟨hcell x (hVP hx), ?_⟩
    have hh := dist_triangle (cell x) x c
    rw [dist_comm (cell x) x] at hh
    linarith [houter x (hVP hx), hball x hx]
  have hpacking : ((V.image cell).card : ℝ) ≤ 2500 := by
    have hh := Submission.Obl.br3_discrete_high_low.separated_ball_card
      hr (by linarith : r ≤ 5 * r) S hsep c
    have hdiv : 5 * r / r = (5 : ℝ) := by field_simp
    rw [hdiv] at hh
    norm_num at hh
    exact (show ((V.image cell).card : ℝ) ≤
      (S.filter (fun q => dist q c ≤ 5 * r)).card by
      exact_mod_cast Finset.card_le_card hcenters).trans (by exact_mod_cast hh)
  have hpercell : ∀ q ∈ V.image cell,
      ((V.filter (fun x => cell x = q)).card : ℝ) ≤ A * C * r ^ d * P.card := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
    have hqS : q ∈ S := hxq ▸ hcell x (hVP hx)
    have hcellsub : P.filter (fun x => cell x = q) ⊆
        P.filter (fun x => dist x q ≤ r) := by
      intro y hy
      obtain ⟨hyP, hyq⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyP, by simpa only [hyq] using houter y hyP⟩
    have hcellcard : ((P.filter (fun x => cell x = q)).card : ℝ) ≤
        C * r ^ d * P.card :=
      (show ((P.filter (fun x => cell x = q)).card : ℝ) ≤
        (P.filter (fun x => dist x q ≤ r)).card by
        exact_mod_cast Finset.card_le_card hcellsub).trans
        (hPnc.count_le hC hd q r hδr)
    have hsub : V.filter (fun x => cell x = q) ⊆
        (P.filter (fun x => cell x = q)).filter (fun x => l ∈ W x) := by
      intro y hy
      obtain ⟨hyV, hyq⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyP, hlW, _⟩ := Finset.mem_filter.mp hyV
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyP, hyq⟩, hlW⟩
    calc
      _ ≤ (((P.filter (fun x => cell x = q)).filter (fun x => l ∈ W x)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ A * (P.filter (fun x => cell x = q)).card := hdegree q hqS
      _ ≤ A * (C * r ^ d * P.card) := mul_le_mul_of_nonneg_left hcellcard hA
      _ = _ := by ring
  change (V.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_image cell V, Nat.cast_sum]
  calc
    _ ≤ ∑ _q ∈ V.image cell, A * C * r ^ d * P.card := Finset.sum_le_sum hpercell
    _ = ((V.image cell).card : ℝ) * (A * C * r ^ d * P.card) := by simp
    _ ≤ 2500 * (A * C * r ^ d * P.card) :=
      mul_le_mul_of_nonneg_right hpacking (by positivity)
    _ = _ := by ring

/-- The degree cap at relative scale `δ/r` gives the own longitudinal
exponent `d-b` after normalizing by the actual retained line population. -/
theorem longitudinal_relative_count_of_centered_cell_degrees
    {δ r d b α η ε K : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hδr : δ ≤ r) (hr1 : r ≤ 1)
    (hd : 0 ≤ d) (hα : 0 ≤ α) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (P S : Finset Plane) (cell : Plane → Plane) (T W : Plane → Finset Plane)
    (hPnc : Nonconcentrated δ d (δ ^ (-η)) P)
    (hsep : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → r ≤ dist q q')
    (hcell : ∀ x ∈ P, cell x ∈ S)
    (houter : ∀ x ∈ P, dist x (cell x) ≤ r)
    (hWT : ∀ x ∈ P, W x ⊆ T x)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (l : Plane) (hl : |l 0| ≤ 1)
    (hdegree : ∀ q ∈ S,
      (((P.filter (fun x => cell x = q)).filter (fun x => l ∈ W x)).card : ℝ) ≤
        (K * (δ / r) ^ (b - α)) * (P.filter (fun x => cell x = q)).card)
    (hline : δ ^ (b + ε) * P.card ≤ ((P.filter (fun x => l ∈ W x)).card : ℝ))
    (z : ℝ) :
    ((P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ r)).card : ℝ) ≤
      (2500 * K) * δ ^ (-(η + α + ε)) * r ^ (d - b) *
        (P.filter (fun x => l ∈ W x)).card := by
  classical
  have hC : 1 ≤ δ ^ (-η) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr hη)
  have hmain := longitudinal_count_of_centered_cell_degrees hr hδr hd hC
    (by positivity : 0 ≤ K * (δ / r) ^ (b - α)) P S cell T W hPnc
    hsep hcell houter hWT hinc l hl hdegree z
  have hcancel : δ ^ (-(b + ε)) * δ ^ (b + ε) = 1 := by
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  have hpop : (P.card : ℝ) ≤
      δ ^ (-(b + ε)) * (P.filter (fun x => l ∈ W x)).card := by
    have hh := mul_le_mul_of_nonneg_left hline
      (Real.rpow_nonneg hδ.le (-(b + ε)))
    rwa [← mul_assoc, hcancel, one_mul] at hh
  have hratio : (δ / r) ^ (b - α) = δ ^ (b - α) * r ^ (α - b) := by
    rw [Real.div_rpow hδ.le hr.le]
    have hneg : α - b = -(b - α) := by ring
    rw [hneg, Real.rpow_neg hr.le]
    ring
  have hδpower : δ ^ (-η) * δ ^ (b - α) * δ ^ (-(b + ε)) =
      δ ^ (-(η + α + ε)) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  have hrpower : r ^ d * r ^ (α - b) = r ^ (d - b + α) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hfactor : 2500 * (K * (δ / r) ^ (b - α)) * δ ^ (-η) * r ^ d *
      δ ^ (-(b + ε)) =
        (2500 * K) * δ ^ (-(η + α + ε)) * r ^ (d - b + α) := by
    rw [hratio]
    calc
      _ = (2500 * K) * (δ ^ (-η) * δ ^ (b - α) * δ ^ (-(b + ε))) *
          (r ^ d * r ^ (α - b)) := by ring
      _ = _ := by rw [hδpower, hrpower]
  calc
    _ ≤ 2500 * (K * (δ / r) ^ (b - α)) * δ ^ (-η) * r ^ d * P.card := hmain
    _ ≤ 2500 * (K * (δ / r) ^ (b - α)) * δ ^ (-η) * r ^ d *
        (δ ^ (-(b + ε)) * (P.filter (fun x => l ∈ W x)).card) :=
      mul_le_mul_of_nonneg_left hpop (by positivity)
    _ = (2500 * K) * δ ^ (-(η + α + ε)) * r ^ (d - b + α) *
        (P.filter (fun x => l ∈ W x)).card := by rw [← mul_assoc, hfactor]
    _ ≤ _ := by
      have hp := Real.rpow_le_rpow_of_exponent_ge hr hr1
        (show d - b ≤ d - b + α by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
