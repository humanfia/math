-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/PencilPrefix.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Mathlib
import Submission.Lib.BR3Incidence
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Obl.br3_critical_sparse_of_kt.Finite

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/PencilPrefix.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open Submission.Lib.BR3Incidence (Plane)

/-- The intercept-label ambiguity at a common pin, with the physical
width in grid units left explicit. -/
theorem pencil_prefix_intercept_close_of_bound {M ρ B : ℝ} (hM : 0 < M)
    (hsmall : M * ρ ≤ B) {p l l' : Plane} (hp : |p 0| ≤ 1)
    (hl : |p 1 - l 0 * p 0 - l 1| ≤ ρ)
    (hl' : |p 1 - l' 0 * p 0 - l' 1| ≤ ρ)
    (hbin : ⌊M * l 0⌋ = (⌊M * l' 0⌋ : ℤ)) :
    |((⌊M * l 1⌋ : ℤ) : ℝ) - ((⌊M * l' 1⌋ : ℤ) : ℝ)| ≤ 2 * B + 2 := by
  have hs := Int.abs_sub_lt_one_of_floor_eq_floor hbin
  have hi := Submission.Lib.BR3Incidence.incident_intercept_bound hp hl hl'
  have hmi := mul_le_mul_of_nonneg_left hi hM.le
  have hs' : M * |l 0 - l' 0| < 1 := by
    simpa only [← mul_sub, abs_mul, abs_of_pos hM] using hs
  have hi' : |M * l 1 - M * l' 1| ≤ 2 * B + 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    nlinarith
  have h := Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le hi'
  linarith

/-- Two incident lines in one slope bin have a bounded difference between
intercept labels. This uses their actual common pin. -/
theorem pencil_prefix_intercept_close {M ρ : ℝ} (hM : 0 < M) (hsmall : M * ρ ≤ 1)
    {p l l' : Plane} (hp : |p 0| ≤ 1)
    (hl : |p 1 - l 0 * p 0 - l 1| ≤ ρ)
    (hl' : |p 1 - l' 0 * p 0 - l' 1| ≤ ρ)
    (hbin : ⌊M * l 0⌋ = (⌊M * l' 0⌋ : ℤ)) :
    |((⌊M * l 1⌋ : ℤ) : ℝ) - ((⌊M * l' 1⌋ : ℤ) : ℝ)| ≤ 4 := by
  convert pencil_prefix_intercept_close_of_bound hM hsmall hp hl hl' hbin using 1
  norm_num

/-- Joint prefix labels over one slope bin have bounded ambiguity. The
constant records the physical width in grid units. -/
theorem pencil_prefix_cells_over_slope_of_bound {M ρ B : ℝ} (hM : 0 < M)
    (hB : 0 ≤ B) (hsmall : M * ρ ≤ B) (S : Finset Plane) (p : Plane)
    (hp : |p 0| ≤ 1) (hinc : ∀ l ∈ S, |p 1 - l 0 * p 0 - l 1| ≤ ρ) (j : ℤ) :
    (((S.filter (fun l => ⌊M * l 0⌋ = j)).image
      (fun l i => (⌊M * l i⌋ : ℤ))).card : ℝ) ≤ (4 * B + 7) ^ 2 := by
  classical
  have h := Submission.Obl.br3_isotropic_grid_projections.integer_diameter_card
    ((S.filter (fun l => ⌊M * l 0⌋ = j)).image (fun l i => (⌊M * l i⌋ : ℤ)))
    (R := 2 * B + 2) (by linarith) (by
      intro c hc c' hc' i
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hlS, hlbin⟩ := Finset.mem_filter.mp hl
      obtain ⟨hl'S, hl'bin⟩ := Finset.mem_filter.mp hl'
      fin_cases i
      · change |((⌊M * l 0⌋ : ℤ) : ℝ) - ((⌊M * l' 0⌋ : ℤ) : ℝ)| ≤ 2 * B + 2
        simp only [hlbin, hl'bin, sub_self, abs_zero]
        linarith
      · exact pencil_prefix_intercept_close_of_bound hM hsmall hp (hinc l hlS)
          (hinc l' hl'S) (hlbin.trans hl'bin.symm))
  convert h using 1
  ring

/-- A pencil's joint prefix population over one slope bin is bounded by an
absolute constant. No relationship between pencils at different points is
assumed. -/
theorem pencil_prefix_cells_over_slope {M ρ : ℝ} (hM : 0 < M) (hsmall : M * ρ ≤ 1)
    (S : Finset Plane) (p : Plane) (hp : |p 0| ≤ 1)
    (hinc : ∀ l ∈ S, |p 1 - l 0 * p 0 - l 1| ≤ ρ) (j : ℤ) :
    (((S.filter (fun l => ⌊M * l 0⌋ = j)).image
      (fun l i => (⌊M * l i⌋ : ℤ))).card : ℝ) ≤ 121 := by
  convert pencil_prefix_cells_over_slope_of_bound hM (by norm_num : (0 : ℝ) ≤ 1)
    hsmall S p hp hinc j using 1
  norm_num

/-- Occupied joint pencil prefixes are controlled by occupied slope bins. -/
theorem pencil_prefix_cells_le_slope {M ρ : ℝ} (hM : 0 < M) (hsmall : M * ρ ≤ 1)
    (S : Finset Plane) (p : Plane) (hp : |p 0| ≤ 1)
    (hinc : ∀ l ∈ S, |p 1 - l 0 * p 0 - l 1| ≤ ρ) :
    ((S.image (fun l i => (⌊M * l i⌋ : ℤ))).card : ℝ) ≤
      121 * (S.image (fun l => (⌊M * l 0⌋ : ℤ))).card := by
  classical
  exact Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers S
    (fun l i => (⌊M * l i⌋ : ℤ)) (fun l => (⌊M * l 0⌋ : ℤ))
    (pencil_prefix_cells_over_slope hM hsmall S p hp hinc)

/-- Exact joint-prefix regularity controls the actual mass in each slope
bin. The cardinality of the pencil is retained without a rounding loss. -/
theorem pencil_prefix_slope_population {M ρ : ℝ} (hM : 0 < M)
    (hsmall : M * ρ ≤ 1) (S : Finset Plane) (p : Plane) (hp : |p 0| ≤ 1)
    (hinc : ∀ l ∈ S, |p 1 - l 0 * p 0 - l 1| ≤ ρ)
    (hreg : ∀ l ∈ S, ∀ l' ∈ S,
      (S.filter (fun z => (fun i => (⌊M * z i⌋ : ℤ)) = (fun i => ⌊M * l i⌋))).card =
      (S.filter (fun z => (fun i => (⌊M * z i⌋ : ℤ)) = (fun i => ⌊M * l' i⌋))).card)
    (j : ℤ) :
    ((S.filter (fun l => ⌊M * l 0⌋ = j)).card : ℝ) *
      (S.image (fun l i => (⌊M * l i⌋ : ℤ))).card ≤ 121 * S.card := by
  classical
  obtain hS | hS := S.eq_empty_or_nonempty
  · simp [hS]
  obtain ⟨l₀, hl₀⟩ := hS
  let q : Plane → Fin 2 → ℤ := fun l i => ⌊M * l i⌋
  let m := (S.filter (fun z => q z = q l₀)).card
  have hpop : ∀ c ∈ S.image q, (S.filter (fun z => q z = c)).card = m := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
    exact hreg l hl l₀ hl₀
  have hmass := Submission.Obl.br3_critical_sparse_of_kt.image_card_mul S q m hpop
  have hbound := Submission.Obl.br3_critical_sparse_of_kt.card_filter_le_image_mul
    S q (fun l => ⌊M * l 0⌋ = j) m (fun c hc => (hpop c hc).le)
  have hcard := pencil_prefix_cells_over_slope hM hsmall S p hp hinc j
  have hbound' : ((S.filter (fun l => ⌊M * l 0⌋ = j)).card : ℝ) ≤ 121 * m := by
    calc
      _ ≤ (((S.filter (fun l => ⌊M * l 0⌋ = j)).image q).card : ℝ) * m := by
        exact_mod_cast hbound
      _ ≤ 121 * m := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
  have hmass' : (S.card : ℝ) = (S.image q).card * (m : ℝ) := by exact_mod_cast hmass
  calc
    _ ≤ (121 * m) * ((S.image q).card : ℝ) :=
      mul_le_mul_of_nonneg_right hbound' (Nat.cast_nonneg _)
    _ = 121 * S.card := by rw [hmass']; ring

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
