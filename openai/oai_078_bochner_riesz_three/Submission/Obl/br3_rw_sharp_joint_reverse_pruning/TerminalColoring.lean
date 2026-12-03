/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/TerminalColoring.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalRounding
import Submission.Obl.br3_weighted_graph_separation.Graph

/-!
# Separation after terminal rounding

A palette depending only on the original block length separates terminal
representatives at the original incidence width. This selects original
rounded vertices and never merges them again.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Duality

open Finset
open scoped BigOperators

abbrev WideColor (M : ℕ) := ZMod M × ZMod M

noncomputable def wideColor (M : ℕ) (h : ℝ) (x : Plane) : WideColor M :=
  ((grid h x).1, (grid h x).2)

noncomputable def wideReps (U : Finset Plane) (M : ℕ) (h : ℝ)
    (c : WideColor M) : Finset Plane := by
  classical
  exact (gridReps U h).filter (fun x => wideColor M h x = c)

/-- Distinct scalar cells with the same residue are separated by the full
modulus, minus the diameter of one cell. -/
theorem wide_scalar_separation {M : ℕ} (hM : 1 ≤ M) {h a b : ℝ} (hh : 0 < h)
    (hcolor : (⌊a / h⌋ : ZMod M) = (⌊b / h⌋ : ZMod M))
    (hne : ⌊a / h⌋ ≠ ⌊b / h⌋) :
    ((M : ℝ) - 1) * h < |a - b| := by
  have hmod : ⌊a / h⌋ ≡ ⌊b / h⌋ [ZMOD (M : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ M).mp hcolor
  have hfar : (M : ℤ) ≤ |⌊b / h⌋ - ⌊a / h⌋| :=
    Int.le_abs_of_dvd (sub_ne_zero.mpr hne.symm) hmod.dvd
  have hfarR : (M : ℝ) ≤ |(⌊b / h⌋ : ℝ) - (⌊a / h⌋ : ℝ)| := by
    exact_mod_cast hfar
  have ha1 := Int.floor_le (a / h)
  have ha2 := Int.lt_floor_add_one (a / h)
  have hb1 := Int.floor_le (b / h)
  have hb2 := Int.lt_floor_add_one (b / h)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hq : (M : ℝ) - 1 < |a / h - b / h| := by
    rcases le_abs'.mp hfarR with hc | hc
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
  have he : a - b = h * (a / h - b / h) := by field_simp
  rw [he, abs_mul, abs_of_pos hh]
  nlinarith

/-- Equal wide colours separate distinct planar cells. -/
theorem wideColor_separation {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h)
    {x y : Plane} (hcolor : wideColor M h x = wideColor M h y)
    (hne : grid h x ≠ grid h y) :
    ((M : ℝ) - 1) * h < dist x y := by
  have hcoord : (grid h x).1 ≠ (grid h y).1 ∨ (grid h x).2 ≠ (grid h y).2 := by
    by_contra hc
    push Not at hc
    exact hne (Prod.ext hc.1 hc.2)
  rcases hcoord with hc | hc
  · have hs := wide_scalar_separation hM hh (congrArg Prod.fst hcolor) hc
    exact hs.trans_le (Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord0_le_dist x y)
  · have hs := wide_scalar_separation hM hh (congrArg Prod.snd hcolor) hc
    exact hs.trans_le (Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord1_le_dist x y)

/-- A wide colour class consists of separated ACTUAL terminal representatives. -/
theorem wideReps_separated {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h)
    (U : Finset Plane) (c : WideColor M) :
    ∀ x ∈ wideReps U M h c, ∀ y ∈ wideReps U M h c, x ≠ y →
      ((M : ℝ) - 1) * h < dist x y := by
  classical
  intro x hx y hy hne
  exact wideColor_separation hM hh
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    (fun h => hne (gridReps_cell_injective (mem_filter.mp hx).1 (mem_filter.mp hy).1 h))

/-- The predecessor inequality pays for the entire terminal colour palette.
Its size depends on N, and never on the depth n. -/
theorem terminal_palette_scale {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (N n : ℕ)
    (hlo : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hhi : ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1))) :
    2 * ρ ≤ (((16 * 2 ^ N : ℕ) : ℝ) - 1) * (1 / (2 : ℝ) ^ (N * n)) := by
  have hn : 1 ≤ n := by
    by_contra hn
    have he : n = 0 := by omega
    simp only [he, Nat.mul_zero, pow_zero, div_one] at hlo
    linarith
  have hexp : N * (n - 1) + N = N * n := by
    have he : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc
      _ = N * (n - 1 + 1) := by ring
      _ = _ := by rw [he]
  have hmesh : 1 / (2 : ℝ) ^ (N * (n - 1)) =
      (2 : ℝ) ^ N * (1 / (2 : ℝ) ^ (N * n)) := by
    rw [← hexp, pow_add]
    field_simp
  rw [hmesh] at hhi
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hh : 0 < 1 / (2 : ℝ) ^ (N * n) := by positivity
  have hlast : (2 : ℝ) ^ N * (1 / (2 : ℝ) ^ (N * n)) ≥
      1 / (2 : ℝ) ^ (N * n) := le_mul_of_one_le_left hh.le hpow
  push_cast
  nlinarith

/-- Original separated points have distinct terminal labels, so the same
wide palette separates them without rounding their parameters. -/
theorem wide_original_points_separated {M : ℕ} (hM : 1 ≤ M) {δ h : ℝ}
    (hh : 0 < h) (hsmall : 2 * h ≤ δ) (P : Finset Plane)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) (c : WideColor M) :
    ∀ x ∈ P.filter (fun z => wideColor M h z = c),
      ∀ y ∈ P.filter (fun z => wideColor M h z = c), x ≠ y →
      ((M : ℝ) - 1) * h < dist x y := by
  classical
  intro x hx y hy hne
  apply wideColor_separation hM hh
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  intro hgrid
  have hlt := Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hh hgrid
  exact (not_lt_of_ge (hsmall.trans (hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne))) hlt

/-- Choose point and line terminal colours by actual retained edge mass.
The selected terminal vertices are never re-rounded. -/
theorem exists_terminal_edge_colours (N : ℕ) (h : ℝ)
    (H : Finset (Plane × Plane)) :
    ∃ (c e : WideColor (16 * 2 ^ N)),
      (H.card : ℝ) ≤ (16 * (2 : ℝ) ^ N) ^ 4 *
        ((H.filter (fun z => wideColor (16 * 2 ^ N) h z.1 = c ∧
          wideColor (16 * 2 ^ N) h z.2 = e)).card : ℝ) := by
  classical
  let : NeZero (16 * 2 ^ N) := ⟨by positivity⟩
  let f : Plane × Plane → WideColor (16 * 2 ^ N) × WideColor (16 * 2 ^ N) := fun z =>
    (wideColor (16 * 2 ^ N) h z.1, wideColor (16 * 2 ^ N) h z.2)
  obtain ⟨ce, hc⟩ := Submission.Obl.br3_weighted_graph_separation.select_color H f (fun _ => 1)
  refine ⟨ce.1, ce.2, ?_⟩
  have hcoeff : (16 * (2 : ℝ) ^ N * (16 * (2 : ℝ) ^ N)) *
      (16 * (2 : ℝ) ^ N * (16 * (2 : ℝ) ^ N)) = (16 * (2 : ℝ) ^ N) ^ 4 := by ring
  simpa only [f, Prod.ext_iff, sum_const, nsmul_eq_mul, mul_one, Fintype.card_prod,
    ZMod.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, WideColor, hcoeff] using hc

end Duality
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
