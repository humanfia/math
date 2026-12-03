-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CanonicalWindows.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalNear
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WindowSource

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CanonicalWindows.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open Finset
open Submission.Lib.BR3Incidence (Nonconcentrated)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

namespace CanonicalPencils

/-- A point law above the actual coarse cutoff6δ supplies the canonical
chart law at3R/4. The factor8 in the inverse radius is sufficient to
respect that cutoff; no higher dimension is used below it. -/
theorem localPoint_nc_of_coarse_cutoff {δ R r d C : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 < r) (hscale : R * r = δ)
    (hd : 0 ≤ d) (hC : 1 ≤ C) (P : Finset Plane) (q : Plane)
    (hNC : Nonconcentrated (6 * δ) d C P) :
    Nonconcentrated (3 * R / 4) d (C * (8 * r) ^ d) (P.image (localPoint r q)) := by
  classical
  intro z u hu hu1
  have hu0 : 0 < u := (by positivity : 0 < 3 * R / 4).trans_le hu
  have hδu : 6 * δ ≤ 8 * r * u := by nlinarith
  have hsub : P.filter (fun x => dist (localPoint r q x) z ≤ u) ⊆
      P.filter (fun x => dist x (sourcePoint r q z) ≤ 8 * r * u) := by
    intro x hx
    obtain ⟨hxP, hxz⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxP, ?_⟩
    have hh := sourcePoint_dist_le hr.le q (localPoint r q x) z
    rw [sourcePoint_localPoint hr.ne'] at hh
    have hradius := mul_le_mul_of_nonneg_left hxz (by positivity : 0 ≤ 6 * r)
    nlinarith only [hh, hradius, mul_nonneg hr.le hu0.le]
  rw [filter_image, card_image_of_injective _ (localPoint_injective hr.ne' q),
    card_image_of_injective _ (localPoint_injective hr.ne' q)]
  calc _ ≤ ((P.filter (fun x => dist x (sourcePoint r q z) ≤ 8 * r * u)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ C * (8 * r * u) ^ d * P.card := hNC.count_le hC hd _ _ hδu
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 8 * r) hu0.le]; ring

/-- Actual point-window branching counts give the canonical point law on
EVERY original parent cell. The constant has no power of the parent mesh:
its scaling cost cancels exactly when the cell is zoomed. -/
theorem canonical_point_nc_of_window_counts {P : Finset Plane}
    {q : ℕ → Plane → Fin 2 → ℤ} {N a k : ℕ} {d B : ℝ}
    (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hreg : ∀ j ≤ a + k, ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hB : 1 ≤ B)
    (hcount : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ d * (P.image (q a)).card ≤
      B * (P.image (q (a + j))).card)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) (origin : Plane) :
    Nonconcentrated (3 * (1 / (2 : ℝ) ^ (N * k)) / 4) d
      ((36 * B * (2 : ℝ) ^ ((N : ℝ) * d)) * (8 : ℝ) ^ d)
      ((P.filter (fun z => q a z = q a x₀)).image
        (localPoint (1 / (2 : ℝ) ^ (N * a)) origin)) := by
  have hNC := point_cell_nc_of_window_counts hN hq hreg hd hd2 hB hcount hx₀
  let M : ℝ := (2 : ℝ) ^ (N * a)
  let K : ℝ := (2 : ℝ) ^ (N * k)
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hscale : (1 / K) * (1 / M) = 1 / (2 : ℝ) ^ (N * (a + k)) := by
    rw [Nat.mul_add, pow_add]
    dsimp only [M, K]
    ring
  have hC : 1 ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * d)) * M ^ d := by
    have h2 : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * d) := Real.one_le_rpow (by norm_num) (by positivity)
    have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
    have hMd : 1 ≤ M ^ d := Real.one_le_rpow hM1 hd
    have hh := one_le_mul_of_one_le_of_one_le hB h2
    have hh' := one_le_mul_of_one_le_of_one_le hh hMd
    nlinarith
  have hh := localPoint_nc_of_coarse_cutoff
    (δ := 1 / (2 : ℝ) ^ (N * (a + k))) (R := 1 / K) (r := 1 / M)
    (by positivity) (by positivity) (by positivity) hscale hd hC
    (P.filter (fun z => q a z = q a x₀)) origin (by convert hNC using 1 <;> ring)
  have hcoef : ((36 * B * (2 : ℝ) ^ ((N : ℝ) * d)) * M ^ d) * (8 * (1 / M)) ^ d =
      (36 * B * (2 : ℝ) ^ ((N : ℝ) * d)) * (8 : ℝ) ^ d := by
    rw [mul_assoc, ← Real.mul_rpow hM.le (by positivity)]
    congr 2
    field_simp
  rw [hcoef] at hh
  exact hh

end CanonicalPencils
end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
