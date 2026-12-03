/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/ReversePopulation.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ReverseBalls

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono)

namespace Pruning

/-- Sharp cell populations give the original-normalized reverse-fibre
bound at every radius. Fine radii use the original point bound; coarse
radii use one fixed block cell size. No prior degree bound is required. -/
theorem reverse_population_of_cells {ρ η d t eps epsc ζ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 ≤ t) (hσ : 0 ≤ d - t)
    (hfine : η + ζ * t ≤ eps)
    (N n : ℕ) (hscale : mesh N n ≤ ρ / 4)
    (hcoarse : 4 * (2 : ℝ) ^ N * ρ ^ (1 - ζ) ≤ 1)
    (hconstant : (((8 * (2 : ℝ) ^ N + 2) ^ 2) + 9 * ((2 : ℝ) ^ N) ^ (d - t)) *
      ρ ^ (eps - epsc) ≤ 1)
    (P : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hPfrost : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card)
    (hgood : ∀ x ∈ P, ∀ l ∈ G x, ∀ k : ℕ, k ≤ n →
      ρ ^ (1 - ζ) ≤ mesh N k → mesh N k ≤ 1 / 4 →
      (((P.filter (fun y => grid (mesh N k) y = grid (mesh N k) x)).filter
        (fun y => l ∈ T y)).card : ℝ) <
          ρ ^ (-epsc) * (mesh N k) ^ (d - t) * P.card * ρ ^ t) :
    ∀ (l z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((P.filter (fun x => l ∈ G x)).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ρ ^ (-eps) * r ^ (d - t) * P.card * ρ ^ t := by
  classical
  let B := (2 : ℝ) ^ N
  have hB : 0 < B := by dsimp [B]; positivity
  let C := (8 * B + 2) ^ 2 + 9 * B ^ (d - t)
  have hcoef (K : ℝ) (hK : 0 ≤ K) (hKC : K ≤ C) :
      K * ρ ^ (-epsc) ≤ ρ ^ (-eps) := by
    have heq : ρ ^ (-epsc) = ρ ^ (eps - epsc) * ρ ^ (-eps) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = (K * ρ ^ (eps - epsc)) * ρ ^ (-eps) := by rw [heq]; ring
      _ ≤ (C * ρ ^ (eps - epsc)) * ρ ^ (-eps) := by gcongr
      _ ≤ 1 * ρ ^ (-eps) := mul_le_mul_of_nonneg_right hconstant (by positivity)
      _ = _ := one_mul _
  obtain ⟨j₀, hj₀n, hw₀4, hw₀ratio⟩ := exists_finer_block_mesh N n
    (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) ≤ 4 by norm_num)
    (by linarith : 4 * mesh N n < 1)
  have hw₀ := mesh_pos N j₀
  have hlo₀ : ρ ^ (1 - ζ) ≤ mesh N j₀ := by
    have hratio := (div_le_iff₀ hw₀).mp hw₀ratio
    have hpos : 0 < 4 * B := by positivity
    dsimp [B] at hpos
    nlinarith
  intro l z r hρr hr1
  have hr : 0 < r := hρ.trans_le hρr
  by_cases hsmall : r ≤ ρ ^ (1 - ζ)
  · have hsub : (P.filter (fun x => l ∈ G x)).filter (fun x => dist x z ≤ r) ⊆
        P.filter (fun x => dist x z ≤ r) := filter_subset_filter _ (filter_subset _ _)
    have hrt : r ^ t ≤ ρ ^ ((1 - ζ) * t) := by
      calc
        _ ≤ (ρ ^ (1 - ζ)) ^ t := Real.rpow_le_rpow hr.le hsmall ht
        _ = _ := (Real.rpow_mul hρ.le _ _).symm
    have hpower : ρ ^ (-η) * ρ ^ ((1 - ζ) * t) ≤ ρ ^ (-eps) * ρ ^ t := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by nlinarith)
    calc
      _ ≤ ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ρ ^ (-η) * r ^ d * P.card := hPfrost z r hρr hr1
      _ = (ρ ^ (-η) * r ^ t) * (r ^ (d - t) * P.card) := by
        have heq : r ^ d = r ^ t * r ^ (d - t) := by
          rw [← Real.rpow_add hr, show t + (d - t) = d by ring]
        rw [heq]
        ring
      _ ≤ (ρ ^ (-η) * ρ ^ ((1 - ζ) * t)) * (r ^ (d - t) * P.card) := by gcongr
      _ ≤ (ρ ^ (-eps) * ρ ^ t) * (r ^ (d - t) * P.card) :=
        mul_le_mul_of_nonneg_right hpower (by positivity)
      _ = _ := by ring
  · by_cases hmedium : r ≤ mesh N j₀
    · obtain ⟨k, hj₀k, hkn, hrk, hkr⟩ :=
        Submission.Obl.br3_rw_multiscale_of_expansion.exists_mesh_near N j₀ n hj₀n r
          (hscale.trans (by linarith)) hmedium
      have hw4 : mesh N k ≤ 1 / 4 := (mesh_mono N hj₀k).trans hw₀4
      have hwk := mesh_pos N k
      have hlo : ρ ^ (1 - ζ) ≤ mesh N k := (le_of_not_ge hsmall).trans hrk
      have hcell (x : Plane) (hx : x ∈ P) (v : Plane) (hv : v ∈ G x) :=
        hgood x hx v hv k hkn hlo hw4
      have hball := reverse_ball_of_sharp_cells (mesh_pos N k) hrk
        (show 0 ≤ ρ ^ (-epsc) * (mesh N k) ^ (d - t) * P.card * ρ ^ t by positivity)
        P T G hGT hcell l z
      have hmesh : (mesh N k) ^ (d - t) ≤ B ^ (d - t) * r ^ (d - t) := by
        calc
          _ ≤ (B * r) ^ (d - t) := Real.rpow_le_rpow (mesh_pos N k).le hkr hσ
          _ = _ := Real.mul_rpow hB.le hr.le
      have hcoeff := hcoef (9 * B ^ (d - t)) (by positivity)
        (by dsimp [C]; nlinarith [sq_nonneg (8 * B + 2)])
      calc
        _ ≤ 9 * (ρ ^ (-epsc) * (mesh N k) ^ (d - t) * P.card * ρ ^ t) := hball
        _ ≤ (9 * B ^ (d - t) * ρ ^ (-epsc)) * r ^ (d - t) * P.card * ρ ^ t := by
          nlinarith [mul_le_mul_of_nonneg_right hmesh
            (show 0 ≤ 9 * ρ ^ (-epsc) * P.card * ρ ^ t by positivity)]
        _ ≤ _ := by gcongr
    · have hcell (x : Plane) (hx : x ∈ P) (v : Plane) (hv : v ∈ G x) :=
        hgood x hx v hv j₀ hj₀n hlo₀ hw₀4
      have hball := reverse_ball_of_sharp_cells_general hw₀ hr.le
        (show 0 ≤ ρ ^ (-epsc) * (mesh N j₀) ^ (d - t) * P.card * ρ ^ t by positivity)
        P T G hGT hcell l z
      have hratio : r / mesh N j₀ ≤ 4 * B :=
        (div_le_div_of_nonneg_right hr1 hw₀.le).trans hw₀ratio
      have hfactor : (2 * r / mesh N j₀ + 2) ^ 2 ≤ (8 * B + 2) ^ 2 := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
        calc
          _ = 2 * (r / mesh N j₀) + 2 := by ring
          _ ≤ _ := by linarith
      have hmesh : (mesh N j₀) ^ (d - t) ≤ r ^ (d - t) :=
        Real.rpow_le_rpow hw₀.le (le_of_not_ge hmedium) hσ
      have hcoeff := hcoef ((8 * B + 2) ^ 2) (sq_nonneg _)
        (by dsimp [C]; nlinarith [Real.rpow_pos_of_pos hB (d - t)])
      calc
        _ ≤ (2 * r / mesh N j₀ + 2) ^ 2 *
            (ρ ^ (-epsc) * (mesh N j₀) ^ (d - t) * P.card * ρ ^ t) := hball
        _ ≤ (8 * B + 2) ^ 2 * (ρ ^ (-epsc) * r ^ (d - t) * P.card * ρ ^ t) := by gcongr
        _ = ((8 * B + 2) ^ 2 * ρ ^ (-epsc)) * r ^ (d - t) * P.card * ρ ^ t := by ring
        _ ≤ _ := by gcongr

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
