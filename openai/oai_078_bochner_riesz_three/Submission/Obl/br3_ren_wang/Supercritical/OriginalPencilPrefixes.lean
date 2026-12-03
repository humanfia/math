import Submission.Obl.br3_ren_wang.Supercritical.Model
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseLayerBounds

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_roots)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos grid_cell_dist_lt)

/-- The ORIGINAL pencil upper ball law supplies the exact prefix-count
certificate used by ordinary window geometry. Root cells are retained,
and no exact regularity is needed for this direction. -/
theorem original_pencil_prefix_bound {ρ η s : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (N j : ℕ) (S : Finset Plane) (hS : S.Nonempty)
    (hbox : ∀ l ∈ S, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hNC : Nonconcentrated ρ s (ρ ^ (-η)) S) (hmesh : ρ ≤ mesh N j) :
    (((S.image (blockGrid N 0)).card : ℝ)) ≤
      (9 * (2 : ℝ) ^ s) * ρ ^ (-η) * (mesh N j) ^ s *
        ((S.image (blockGrid N j)).card : ℝ) := by
  classical
  have hmeshpos := mesh_pos N j
  let B := ρ ^ (-η) * (2 * mesh N j) ^ s * S.card
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hfiber (b : Fin 2 → ℤ) :
      ((S.filter (fun l => blockGrid N j l = b)).card : ℝ) ≤ B := by
    by_cases hne : (S.filter (fun l => blockGrid N j l = b)).Nonempty
    · obtain ⟨l, hl⟩ := hne
      have hsub : S.filter (fun v => blockGrid N j v = b) ⊆
          S.filter (fun v => dist v l ≤ 2 * mesh N j) := by
        intro v hv
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1,
          (grid_cell_dist_lt N j ((mem_filter.mp hv).2.trans (mem_filter.mp hl).2.symm)).le⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans
        (hNC.count_le hC hs l (2 * mesh N j) (by linarith [mesh_pos N j]))
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp only [card_empty, Nat.cast_zero]
      dsimp [B]
      positivity
  have hcount := Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers
    S (blockGrid N j) hfiber
  have hSpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hone : 1 ≤ ρ ^ (-η) * (2 * mesh N j) ^ s *
      ((S.image (blockGrid N j)).card : ℝ) := by
    apply le_of_mul_le_mul_left (a := (S.card : ℝ)) _ hSpos
    dsimp only [B] at hcount
    convert hcount using 1 <;> ring
  have hroot : (((S.image (blockGrid N 0)).card : ℝ)) ≤ 9 :=
    Nat.cast_le.mpr (blockGrid_roots N S hbox)
  apply hroot.trans
  have hh := mul_le_mul_of_nonneg_left hone (show (0 : ℝ) ≤ 9 by norm_num)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mesh_pos N j).le] at hh
  convert hh using 1 <;> ring

/-- A stronger source tolerance pays all fixed root/cell constants in
the ordinary-window prefix certificate, uniformly before `N`. -/
theorem RegularSource.original_pencil_prefix_allowance {ρ η s d ζ : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (src : RegularSource ρ η s d N n P m T)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hηζ : η ≤ ζ / 2) (hbudget : 18 * ρ ^ (ζ / 2) ≤ 1)
    (x : Plane) (hx : x ∈ P) (j : ℕ) (hmesh : ρ ≤ mesh N j) :
    (((T x).image (blockGrid N 0)).card : ℝ) ≤
      ρ ^ (-ζ) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card := by
  have hmeshpos := mesh_pos N j
  have hT := src.cfg.2.2.2.2.2 x hx
  have hne : (T x).Nonempty := card_pos.mp (by rw [hT.1]; exact src.cfg.2.2.2.2.1)
  have hh := original_pencil_prefix_bound hρ hρ1.le hη hs N j (T x) hne hT.2.1 hT.2.2.2.1 hmesh
  have hcoef18 : 9 * (2 : ℝ) ^ s ≤ 18 := by
    have hp : (2 : ℝ) ^ s ≤ 2 := by
      convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1 using 1
      norm_num
    linarith
  have hcoef : (9 * (2 : ℝ) ^ s) * ρ ^ (-η) ≤ ρ ^ (-ζ) :=
    Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain.coefficient_rpow_le
      hρ hρ1.le (by positivity)
      ((mul_le_mul_of_nonneg_right hcoef18 (by positivity)).trans hbudget) (by linarith)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Nat.cast_nonneg _))

end Submission.Obl.br3_ren_wang.Supercritical
