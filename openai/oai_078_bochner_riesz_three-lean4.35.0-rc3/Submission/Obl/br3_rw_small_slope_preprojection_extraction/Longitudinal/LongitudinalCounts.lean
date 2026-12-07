/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/LongitudinalCounts.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LocalDegreePruning
import Submission.Obl.br3_rw_critical_endpoint.Light

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual plane_dist_le)

/-- Cellwise line-degree bounds give an actual longitudinal interval
bound. A width-`δ` tube intersected with an interval of length `2u`,
where `δ ≤ u`, meets at most nine cells of side `4u`. -/
theorem longitudinal_count_of_cell_degrees {δ u d C A : ℝ}
    (_hδ : 0 < δ) (hu : 0 < u) (hδu : δ ≤ u)
    (hd : 0 ≤ d) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (P : Finset Plane) (T W : Plane → Finset Plane)
    (hPnc : Nonconcentrated δ d C P)
    (hWT : ∀ x ∈ P, W x ⊆ T x)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (l : Plane) (hl : |l 0| ≤ 1)
    (hdegree : ∀ i ∈ P.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (4 * u)),
      (((P.filter (fun x => Submission.Obl.br3_rw_critical_endpoint.Boot.cell (4 * u) x = i)).filter
        (fun x => l ∈ W x)).card : ℝ) ≤
          A * (P.filter (fun x => Submission.Obl.br3_rw_critical_endpoint.Boot.cell (4 * u) x = i)).card)
    (z : ℝ) :
    ((P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ u)).card : ℝ) ≤
      9 * A * C * (8 * u) ^ d * P.card := by
  classical
  let S := P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ u)
  let c : Plane := !₂[z, l 0 * z + l 1]
  let cell := Submission.Obl.br3_rw_critical_endpoint.Boot.cell (4 * u)
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hball : ∀ x ∈ S, dist x c ≤ 4 * u := by
    intro x hx
    obtain ⟨hxP, hlW, hxz⟩ := Finset.mem_filter.mp hx
    have hres := hinc x hxP l (hWT x hxP hlW)
    have hheight : |x 1 - (l 0 * z + l 1)| ≤ 2 * u := by
      calc
        _ = |residual x l + l 0 * (x 0 - z)| := by
          congr 1
          dsimp [Submission.Lib.BR3Incidence.residual]
          ring
        _ ≤ |residual x l| + |l 0 * (x 0 - z)| := abs_add_le _ _
        _ ≤ δ + 1 * u := by rw [abs_mul]; exact add_le_add hres (mul_le_mul hl hxz (abs_nonneg _) (by norm_num))
        _ ≤ 2 * u := by linarith
    have hc0 : c 0 = z := by simp [c]
    have hc1 : c 1 = l 0 * z + l 1 := by simp [c]
    have hh := plane_dist_le x c
    rw [hc0, hc1] at hh
    linarith
  have hcells : (S.image cell).card ≤ 9 :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.cells_of_ball_card (by positivity) S c hball
  have hpercell : ∀ i ∈ S.image cell,
      ((S.filter (fun x => cell x = i)).card : ℝ) ≤ A * C * (8 * u) ^ d * P.card := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
    have hiP : i ∈ P.image cell := Finset.mem_image.mpr ⟨x, hSP hx, hxi⟩
    have hcellsub : P.filter (fun y => cell y = i) ⊆ P.filter (fun y => dist y x ≤ 8 * u) := by
      intro y hy
      obtain ⟨hyP, hyi⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyP, ?_⟩
      have heq : cell y = cell x := hyi.trans hxi.symm
      have hh := Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq
        (by positivity : 0 < 4 * u) heq
      linarith
    have hcellcard : ((P.filter (fun y => cell y = i)).card : ℝ) ≤
        C * (8 * u) ^ d * P.card := by
      exact (show ((P.filter (fun y => cell y = i)).card : ℝ) ≤
        ((P.filter (fun y => dist y x ≤ 8 * u)).card : ℝ) by
          exact_mod_cast Finset.card_le_card hcellsub).trans
        (hPnc.count_le hC hd x (8 * u) (by linarith))
    have hsub : S.filter (fun x => cell x = i) ⊆
        (P.filter (fun x => cell x = i)).filter (fun x => l ∈ W x) := by
      intro y hy
      obtain ⟨hyS, hyi⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyP, hlW, hyz⟩ := Finset.mem_filter.mp hyS
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyP, hyi⟩, hlW⟩
    calc
      _ ≤ (((P.filter (fun x => cell x = i)).filter (fun x => l ∈ W x)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ A * (P.filter (fun x => cell x = i)).card := hdegree i hiP
      _ ≤ A * (C * (8 * u) ^ d * P.card) :=
        mul_le_mul_of_nonneg_left hcellcard hA
      _ = _ := by ring
  change (S.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_image cell S, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ S.image cell, A * C * (8 * u) ^ d * P.card := Finset.sum_le_sum hpercell
    _ = ((S.image cell).card : ℝ) * (A * C * (8 * u) ^ d * P.card) := by simp
    _ ≤ 9 * (A * C * (8 * u) ^ d * P.card) := by
      have hcells' : ((S.image cell).card : ℝ) ≤ 9 := by exact_mod_cast hcells
      exact mul_le_mul_of_nonneg_right hcells' (by positivity)
    _ = _ := by ring

/-- On a line retaining at least `δ^(b+ε)` of the point population, the
local degree cap from exponent `b` gives the longitudinal exponent `d-b`.
All losses are explicit; no normalization of a thin tube is hidden. -/
theorem longitudinal_relative_count_of_cell_degrees {δ u d b α η ε K : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hδu : δ ≤ u) (hu1 : u ≤ 1)
    (hd : 0 ≤ d) (hα : 0 ≤ α) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (P : Finset Plane) (T W : Plane → Finset Plane)
    (hPnc : Nonconcentrated δ d (δ ^ (-η)) P)
    (hWT : ∀ x ∈ P, W x ⊆ T x)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (l : Plane) (hl : |l 0| ≤ 1)
    (hdegree : ∀ i ∈ P.image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell (4 * u)),
      (((P.filter (fun x => Submission.Obl.br3_rw_critical_endpoint.Boot.cell (4 * u) x = i)).filter
        (fun x => l ∈ W x)).card : ℝ) ≤
          (K * (δ / (4 * u)) ^ (b - α)) *
            (P.filter (fun x => Submission.Obl.br3_rw_critical_endpoint.Boot.cell (4 * u) x = i)).card)
    (hline : δ ^ (b + ε) * P.card ≤ ((P.filter (fun x => l ∈ W x)).card : ℝ))
    (z : ℝ) :
    ((P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ u)).card : ℝ) ≤
      (9 * K * (8 : ℝ) ^ d * (4 : ℝ) ^ (α - b)) *
        δ ^ (-(η + α + ε)) * u ^ (d - b) *
          (P.filter (fun x => l ∈ W x)).card := by
  classical
  have hC : 1 ≤ δ ^ (-η) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr hη)
  have hmain := longitudinal_count_of_cell_degrees hδ hu hδu hd hC
    (by positivity : 0 ≤ K * (δ / (4 * u)) ^ (b - α)) P T W hPnc hWT hinc l hl hdegree z
  have hcancel : δ ^ (-(b + ε)) * δ ^ (b + ε) = 1 := by
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  have hpop : (P.card : ℝ) ≤
      δ ^ (-(b + ε)) * (P.filter (fun x => l ∈ W x)).card := by
    have hh := mul_le_mul_of_nonneg_left hline (Real.rpow_nonneg hδ.le (-(b + ε)))
    rwa [← mul_assoc, hcancel, one_mul] at hh
  have hratio : (δ / (4 * u)) ^ (b - α) =
      δ ^ (b - α) * (4 : ℝ) ^ (α - b) * u ^ (α - b) := by
    rw [Real.div_rpow hδ.le (by positivity), Real.mul_rpow (by norm_num) hu.le]
    have hneg : α - b = -(b - α) := by ring
    rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_neg hu.le]
    ring
  have hδpower : δ ^ (-η) * δ ^ (b - α) * δ ^ (-(b + ε)) =
      δ ^ (-(η + α + ε)) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  have hupower : u ^ d * u ^ (α - b) = u ^ (d - b + α) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hfactor : 9 * (K * (δ / (4 * u)) ^ (b - α)) * δ ^ (-η) *
      (8 * u) ^ d * δ ^ (-(b + ε)) =
        (9 * K * (8 : ℝ) ^ d * (4 : ℝ) ^ (α - b)) *
          δ ^ (-(η + α + ε)) * u ^ (d - b + α) := by
    rw [hratio, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hu.le]
    calc
      _ = (9 * K * (8 : ℝ) ^ d * (4 : ℝ) ^ (α - b)) *
          (δ ^ (-η) * δ ^ (b - α) * δ ^ (-(b + ε))) *
          (u ^ d * u ^ (α - b)) := by ring
      _ = _ := by rw [hδpower, hupower]
  calc
    _ ≤ 9 * (K * (δ / (4 * u)) ^ (b - α)) * δ ^ (-η) * (8 * u) ^ d * P.card := hmain
    _ ≤ 9 * (K * (δ / (4 * u)) ^ (b - α)) * δ ^ (-η) * (8 * u) ^ d *
        (δ ^ (-(b + ε)) * (P.filter (fun x => l ∈ W x)).card) :=
      mul_le_mul_of_nonneg_left hpop (by positivity)
    _ = (9 * K * (8 : ℝ) ^ d * (4 : ℝ) ^ (α - b)) *
        δ ^ (-(η + α + ε)) * u ^ (d - b + α) *
          (P.filter (fun x => l ∈ W x)).card := by rw [← mul_assoc, hfactor]
    _ ≤ _ := by
      have hp := Real.rpow_le_rpow_of_exponent_ge hu hu1 (show d - b ≤ d - b + α by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
