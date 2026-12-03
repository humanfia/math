-- Adapted from this LOT tree, o088/x0331, commit 73f692ec.
-- Source: Submission/Obl/br3_rw_pointwise_abc_recurrence/RectangleWindowTags.lean.
-- Own strip-count geometry of x0331. Existing provenance is retained.
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowGeometry
import Submission.Lib.BR3TubeChart
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsFinite

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang
namespace WindowRectangles

open scoped BigOperators Classical
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (roundGrid)

/-- A thin strip and a common slope cell determine the intercept in the
actual parent-cell pencil chart. The point may vary throughout the strip. -/
theorem pencil_chart_intercept_of_strip {r δ A a b : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (o x l : Plane) (hx : |x 0 - o 0| ≤ r) (hl : |l 0 - a| ≤ δ)
    (hstrip : |x 1 - a * x 0 - b| ≤ A * r * δ)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ r * δ) :
    |pencilChart r o l 1 - (a * o 0 + b - o 1) / (4 * r)| ≤ (A + 2) * δ / 4 := by
  have hprod : |(l 0 - a) * (x 0 - o 0)| ≤ δ * r := by
    rw [abs_mul]
    exact mul_le_mul hl hx (abs_nonneg _) hδ
  have hnum : |l 1 + (l 0 - a) * o 0 - b| ≤ (A + 2) * r * δ := by
    calc
      _ = |(x 1 - a * x 0 - b) - (l 0 - a) * (x 0 - o 0) -
          (x 1 - l 0 * x 0 - l 1)| := by congr 1; ring
      _ ≤ |(x 1 - a * x 0 - b) - (l 0 - a) * (x 0 - o 0)| +
          |x 1 - l 0 * x 0 - l 1| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
          ((x 1 - a * x 0 - b) - (l 0 - a) * (x 0 - o 0)) (-(x 1 - l 0 * x 0 - l 1))
      _ ≤ |x 1 - a * x 0 - b| + |(l 0 - a) * (x 0 - o 0)| +
          |x 1 - l 0 * x 0 - l 1| := by
        have hh : |(x 1 - a * x 0 - b) - (l 0 - a) * (x 0 - o 0)| ≤
            |x 1 - a * x 0 - b| + |(l 0 - a) * (x 0 - o 0)| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (x 1 - a * x 0 - b) (-((l 0 - a) * (x 0 - o 0)))
        linarith only [hh]
      _ ≤ (A + 2) * r * δ := by nlinarith only [hstrip, hprod, hinc]
  rw [pencilChart_one]
  have heq : (l 1 + l 0 * o 0 - o 1) / (4 * r) - (a * o 0 + b - o 1) / (4 * r) =
      (l 1 + (l 0 - a) * o 0 - b) / (4 * r) := by ring
  rw [heq, abs_div, abs_of_pos (show 0 < 4 * r by positivity)]
  apply (div_le_iff₀ (show 0 < 4 * r by positivity)).mpr
  nlinarith only [hnum]

private theorem exists_roundGrid_cover {σ R₀ R₁ c₀ c₁ : ℝ}
    (hσ : 0 < σ) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) :
    ∃ K : Finset Plane, (K.card : ℝ) ≤ (2 * R₀ / σ + 2) * (2 * R₁ / σ + 2) ∧
      ∀ v : Plane, |v 0 - c₀| ≤ R₀ → |v 1 - c₁| ≤ R₁ → roundGrid σ v ∈ K := by
  let I₀ := Finset.Icc ⌊(c₀ - R₀) / σ⌋ ⌊(c₀ + R₀) / σ⌋
  let I₁ := Finset.Icc ⌊(c₁ - R₁) / σ⌋ ⌊(c₁ + R₁) / σ⌋
  let vgrid : ℤ × ℤ → Plane := fun z => WithLp.toLp 2 ![(z.1 : ℝ) * σ, (z.2 : ℝ) * σ]
  refine ⟨(I₀.product I₁).image vgrid, ?_, ?_⟩
  · have hI (c R : ℝ) (hR : 0 ≤ R) :
        ((Finset.Icc ⌊(c - R) / σ⌋ ⌊(c + R) / σ⌋).card : ℝ) ≤ 2 * R / σ + 2 := by
      have hh := Submission.Lib.BR3TubeChart.cast_card_Icc_floor_le
        (show (c - R) / σ ≤ (c + R) / σ by gcongr; linarith only [hR])
      convert hh using 1 <;> ring
    have hcard : (((I₀.product I₁).image vgrid).card : ℝ) ≤ (I₀.card : ℝ) * I₁.card := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_product I₀ I₁))
    exact hcard.trans (mul_le_mul (hI c₀ R₀ hR₀) (hI c₁ R₁ hR₁)
      (Nat.cast_nonneg _) (by positivity))
  · intro v hv₀ hv₁
    have hcoord (c R v : ℝ) (hv : |v - c| ≤ R) :
        ⌊v / σ⌋ ∈ Finset.Icc ⌊(c - R) / σ⌋ ⌊(c + R) / σ⌋ := by
      have hh := abs_le.mp hv
      exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr; linarith only [hh.1]),
        Int.floor_mono (by gcongr; linarith only [hh.2])⟩
    apply Finset.mem_image.mpr
    refine ⟨(⌊v 0 / σ⌋, ⌊v 1 / σ⌋), Finset.mem_product.mpr
      ⟨hcoord c₀ R₀ (v 0) hv₀, hcoord c₁ R₁ (v 1) hv₁⟩, ?_⟩
    ext i
    fin_cases i <;> rfl

/-- ONE finite window-tag cover is fixed by the rectangle and parent cell,
before any point population or pencil is selected. It covers the entire
original slope cell, including lines at other points of the rectangle. -/
theorem exists_pencil_window_cover_of_strip {r δ A a b : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hA : 0 ≤ A) (o : Plane) :
    ∃ K : Finset Plane, (K.card : ℝ) ≤ 10 * (2 * A + 6) ∧
      ∀ x l : Plane, |x 0 - o 0| ≤ r → |l 0 - a| ≤ δ →
        |x 1 - a * x 0 - b| ≤ A * r * δ →
        |x 1 - l 0 * x 0 - l 1| ≤ r * δ →
        roundGrid (δ / 4) (pencilChart r o l) ∈ K := by
  obtain ⟨K, hK, hcover⟩ := exists_roundGrid_cover
    (σ := δ / 4) (R₀ := δ) (R₁ := (A + 2) * δ / 4)
    (c₀ := a) (c₁ := (a * o 0 + b - o 1) / (4 * r))
    (by positivity) hδ.le (by positivity)
  refine ⟨K, ?_, ?_⟩
  · have heq : (2 * δ / (δ / 4) + 2) * (2 * ((A + 2) * δ / 4) / (δ / 4) + 2) =
        10 * (2 * A + 6) := by field_simp; ring
    exact heq ▸ hK
  · intro x l hx hl hstrip hinc
    apply hcover
    · simpa only [pencilChart_zero] using hl
    · exact pencil_chart_intercept_of_strip hr hδ.le o x l hx hl hstrip hinc

/-- The universal tag cover bounds line ambiguity on ANY later law.
Its conditioning labels may depend on both the point and the line. -/
theorem conditional_pencil_chart_grid_entropy_in_strip
    {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (x l : Ω → Plane) (query : Ω → Q) (o : Q → Plane) (a b : Q → ℝ)
    {r δ A : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hgeom : ∀ ω, 0 < p ω → |x ω 0 - o (query ω) 0| ≤ r ∧ |l ω 0 - a (query ω)| ≤ δ ∧
      |x ω 1 - a (query ω) * x ω 0 - b (query ω)| ≤ A * r * δ ∧
      |x ω 1 - l ω 0 * x ω 0 - l ω 1| ≤ r * δ) :
    Obs.condEnt p (fun ω => roundGrid (δ / 4) (pencilChart r (o (query ω)) (l ω))) query ≤
      Real.log (10 * (2 * A + 6)) := by
  have hh := Obs.condEnt_le_log_of_card hp
    (fun ω => roundGrid (δ / 4) (pencilChart r (o (query ω)) (l ω))) query
    (N := 10 * (2 * A + 6)) (by
      intro ω hω
      obtain ⟨K, hK, hcover⟩ := exists_pencil_window_cover_of_strip
        (a := a (query ω)) (b := b (query ω)) hr hδ hA (o (query ω))
      apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hK
      intro v hv
      obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hpos, hquery⟩ := (Finset.mem_filter.mp hω').2
      have hg := hgeom ω' hpos
      simp only [hquery] at hg ⊢
      exact hcover (x ω') (l ω') hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
  simpa only [hprob, one_mul, mul_one] using hh

end WindowRectangles
end Submission.Obl.br3_ren_wang
