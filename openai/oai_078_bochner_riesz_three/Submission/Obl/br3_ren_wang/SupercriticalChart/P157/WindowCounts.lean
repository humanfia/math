-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/WindowCounts.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/WindowCounts.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open Submission.Obl.br3_rw_multiscale_of_expansion (cell cells)

/-- Exact regularity identifies every parent window's occupied count with
the ratio of the global prefix counts, using no approximate division. -/
theorem regular_children_mul_roots {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (f g : X → Y)
    (href : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y)
    (hf : ∀ x ∈ P, ∀ y ∈ P, (cell P f x).card = (cell P f y).card)
    (hg : ∀ x ∈ P, ∀ y ∈ P, (cell P g x).card = (cell P g y).card)
    {x : X} (hx : x ∈ P) :
    (cells (cell P f x) g).card * (cells P f).card = (cells P g).card := by
  have hp := Finset.card_pos.mpr (Submission.Obl.br3_rw_multiscale_of_expansion.cell_nonempty
    (q := g) hx)
  have hcoarse := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    P f x hx (fun y hy => hf y hy x hx)
  have hfine := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
    P g x hx (fun y hy => hg y hy x hx)
  have hwindow := Submission.Obl.br3_rw_multiscale_of_expansion.population_eq_children_mul
    P f g x hx href (fun y hy => hg y hy x hx)
  apply Nat.eq_of_mul_eq_mul_right hp
  calc
    ((cells (cell P f x) g).card * (cells P f).card) * (cell P g x).card =
        (cells P f).card * ((cells (cell P f x) g).card * (cell P g x).card) := by ring
    _ = (cells P f).card * (cell P f x).card := by rw [← hwindow]
    _ = P.card := hcoarse.symm
    _ = (cells P g).card * (cell P g x).card := hfine

/-- The strict product witness is exactly a strict product of actual
branching populations inside any occupied point cell and pencil root. -/
theorem strict_product_iff_actual_branches
    {X Y Z W : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : Finset X) (S : Finset Y) (f g : X → Z) (h j : Y → W)
    (hfg : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y)
    (hhj : ∀ l ∈ S, ∀ l' ∈ S, j l = j l' → h l = h l')
    (hf : ∀ x ∈ P, ∀ y ∈ P, (cell P f x).card = (cell P f y).card)
    (hg : ∀ x ∈ P, ∀ y ∈ P, (cell P g x).card = (cell P g y).card)
    (hh : ∀ l ∈ S, ∀ l' ∈ S, (cell S h l).card = (cell S h l').card)
    (hj : ∀ l ∈ S, ∀ l' ∈ S, (cell S j l).card = (cell S j l').card)
    {x : X} (hx : x ∈ P) {l : Y} (hl : l ∈ S) (Λ : ℝ) :
    Λ * (cells P f).card * (cells S h).card <
        ((cells P g).card : ℝ) * (cells S j).card ↔
      Λ < ((cells (cell P f x) g).card : ℝ) * (cells (cell S h l) j).card := by
  have hP := regular_children_mul_roots P f g hfg hf hg hx
  have hS := regular_children_mul_roots S h j hhj hh hj hl
  have hPpos : (0 : ℝ) < (cells P f).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨f x, Finset.mem_image_of_mem f hx⟩
  have hSpos : (0 : ℝ) < (cells S h).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨h l, Finset.mem_image_of_mem h hl⟩
  rw [← hP, ← hS, Nat.cast_mul, Nat.cast_mul]
  have heq : (((cells (cell P f x) g).card : ℝ) * (cells P f).card) *
        ((cells (cell S h l) j).card * (cells S h).card) =
      (((cells (cell P f x) g).card : ℝ) * (cells (cell S h l) j).card) *
        ((cells P f).card * (cells S h).card) := by ring
  rw [heq, mul_assoc]
  exact mul_lt_mul_iff_left₀ (mul_pos hPpos hSpos)

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
