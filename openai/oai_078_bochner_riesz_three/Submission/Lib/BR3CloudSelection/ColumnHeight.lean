-- Adapted from: here:o163
-- Own code of x0596, developed in Submission/Obl/br3_eps_regular_pin_chart/ColumnHeight.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part31
import Submission.Lib.BR3Incidence

/-!
# Fine projection counts in one coarse column

This is the affine-coordinate adapter of the accepted
`TubeCoordinates.column_height_card_at_width`. It counts distinct original
projection bins, with no change to the point or incident-line populations.
-/

namespace Submission.Lib.BR3CloudSelection

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
  (height rounded column_height_card_at_width)

noncomputable def pointShear (a : ℝ) (x : Plane) : ℝ × ℝ := (x 0, x 1 - a * x 0)
noncomputable def lineShear (a : ℝ) (l : Plane) : ℝ × ℝ := (l 0 - a, l 1)

theorem pointShear_injective (a : ℝ) : Function.Injective (pointShear a) := by
  intro x y h
  have h0 : x 0 = y 0 := congrArg Prod.fst h
  have h1 : x 1 - a * x 0 = y 1 - a * y 0 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact h0
  · change x 1 = y 1
    rw [h0] at h1
    linarith

theorem lineShear_injective (a : ℝ) : Function.Injective (lineShear a) := by
  intro l l' h
  have h0 : l 0 - a = l' 0 - a := congrArg Prod.fst h
  have h1 : l 1 = l' 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · change l 0 = l' 0
    linarith
  · exact h1

theorem shear_incidence (a : ℝ) (x l : Plane) :
    (pointShear a x).2 - height (lineShear a l) (pointShear a x).1 =
      x 1 - l 0 * x 0 - l 1 := by
  dsimp [pointShear, lineShear, height]
  ring

/-- If each original point in a column uses at least `M` lines with slopes
within `Δ` of `a`, there are at most `8 * #L / M` distinct fine projection bins.
The independent column width is required only to satisfy `Δ * w ≤ ρ`. -/
theorem column_projection_count_le (P L : Finset Plane) {ρ Δ w c M a : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hscale : Δ * w ≤ ρ)
    (hcolumn : ∀ x ∈ P, |x 0 - c| ≤ w)
    (hslope : ∀ l ∈ L, |l 0 - a| ≤ Δ)
    (hdegree : ∀ x ∈ P,
      M ≤ ((L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ ρ)).card : ℝ)) :
    M * ((P.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋)).card : ℝ) ≤
      8 * (L.card : ℝ) := by
  classical
  let P' := P.image (pointShear a)
  let L' := L.image (lineShear a)
  have hdegree' : ∀ p ∈ P',
      M ≤ ((L'.filter (fun l => |p.2 - height l p.1| ≤ ρ)).card : ℝ) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    have heq : L'.filter (fun l => |(pointShear a x).2 -
        height l (pointShear a x).1| ≤ ρ) =
        (L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ ρ)).image (lineShear a) := by
      simp only [L', filter_image, shear_incidence]
    rw [heq, card_image_of_injective _ (lineShear_injective a)]
    exact hdegree x hx
  have h := column_height_card_at_width P' L' (c := c) hρ hΔ hscale
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact hcolumn x hx)
    (by
      intro l hl
      obtain ⟨l0, hl0, rfl⟩ := mem_image.mp hl
      exact hslope l0 hl0) hdegree'
  have hround (x : Plane) : rounded (ρ / Δ) ((x 1 - a * x 0) / Δ) =
      (ρ / Δ) * (⌊(x 1 - a * x 0) / ρ⌋ : ℝ) := by
    unfold rounded
      Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex
    congr 2
    field_simp
  have himage : P'.image (fun p => rounded (ρ / Δ) (p.2 / Δ)) =
      (P.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋)).image
        (fun j : ℤ => (ρ / Δ) * (j : ℝ)) := by
    simp only [P', image_image]
    apply image_congr
    intro x _
    exact hround x
  have hinj : Function.Injective (fun j : ℤ => (ρ / Δ) * (j : ℝ)) := by
    intro j j' heq
    have hcast := (mul_left_cancel₀ (div_pos hρ hΔ).ne' heq)
    exact_mod_cast hcast
  rw [himage, card_image_of_injective _ hinj, show L'.card = L.card by
    exact card_image_of_injective _ (lineShear_injective a)] at h
  exact h

/-- The same bound when line populations are assigned by an arbitrary
incidence relation. This keeps their original labels instead of filling in
all possible nearby lines. -/
theorem assigned_column_projection_count_le (P L : Finset Plane)
    (T : Plane → Finset Plane) {ρ Δ w c M a : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hscale : Δ * w ≤ ρ)
    (hcolumn : ∀ x ∈ P, |x 0 - c| ≤ w)
    (hslope : ∀ l ∈ L, |l 0 - a| ≤ Δ)
    (hdegree : ∀ x ∈ P, M ≤ ((T x ∩ L).card : ℝ))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    M * ((P.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋)).card : ℝ) ≤
      8 * (L.card : ℝ) := by
  apply column_projection_count_le P L hρ hΔ hscale hcolumn hslope
  intro x hx
  apply (hdegree x hx).trans
  exact Nat.cast_le.mpr (card_le_card (by
    intro l hl
    obtain ⟨hlT, hlL⟩ := mem_inter.mp hl
    exact mem_filter.mpr ⟨hlL, hinc x hx l hlT⟩))

end Submission.Lib.BR3CloudSelection
