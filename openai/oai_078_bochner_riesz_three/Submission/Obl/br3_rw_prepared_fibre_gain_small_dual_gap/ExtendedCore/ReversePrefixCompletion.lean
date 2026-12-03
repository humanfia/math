-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/ReversePrefixCompletion.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.FrozenReversePrefixes
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ReverseBalls
import Submission.Lib.BR3TwoSided.Packing

/-!
# Complete mesoscopic reverse prefix control

This extends the original-rate pruning proved on this same obligation by
x0799 (commit 7efacf3a). Coarse scales use the bounded planar box; fine
scales use actual point separation and an adjacent mesoscopic mesh. The
packing and grid comparisons are imported from accepted libraries.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReversePrefixCompletion

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh mesh_pos mesh_mono exists_mesh_near)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (grid)

/-- An actual separated set has bounded multiplicity in a grid whose
mesh is at most a fixed multiple of its separation. -/
theorem card_le_coarse_cells {ρ h B : ℝ} (hρ : 0 < ρ) (hρh : ρ ≤ h)
    (hhB : h ≤ B * ρ) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) :
    (S.card : ℝ) ≤ (400 * B ^ 2) * (S.image (grid h)).card := by
  classical
  have hh : 0 < h := hρ.trans_le hρh
  have hB : 0 < B := by nlinarith
  apply Submission.Obl.br3_isotropic_uniform_rate_gap.card_le_fiber_bound
  intro b hb
  obtain ⟨x₀, hx₀, hxb⟩ := mem_image.mp hb
  have hsub : S.filter (fun x => grid h x = b) ⊆
      S.filter (fun x => dist x x₀ ≤ 2 * h) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hh
        ((mem_filter.mp hx).2.trans hxb.symm)).le⟩
  have hpack := Submission.Lib.BR3TwoSided.Packing.separated_ball_card hρ
    (by linarith : ρ ≤ 2 * h) S hsep x₀
  have hratio : 2 * h / ρ ≤ 2 * B := by
    apply (div_le_iff₀ hρ).mpr
    nlinarith
  have hp : 100 * (2 * h / ρ) ^ 2 ≤ 400 * B ^ 2 := by
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2 * h / ρ)
      (by positivity : 0 ≤ 2 * B) |>.mpr hratio]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hpack.trans hp)

/-- Occupied cells of any bounded point set obey the planar box cap. -/
theorem box_prefix_bound {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (S : Finset Plane) (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    ((S.image (grid h)).card : ℝ) ≤ 36 * h ^ (-2 : ℝ) := by
  classical
  have hball : S.filter (fun x => dist x 0 ≤ 2) = S := by
    apply filter_eq_self.mpr
    intro x hx
    have hd := Submission.Lib.BR3Incidence.plane_dist_le x 0
    simp only [PiLp.zero_apply, sub_zero] at hd
    linarith [(hbox x hx).1, (hbox x hx).2]
  have hg : (((S.filter (fun x => dist x 0 ≤ 2)).image (grid h)).card : ℝ) ≤
      (2 * 2 / h + 2) ^ 2 :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale.gridCell_ball_card
      S (0 : Plane) hh (by norm_num : (0 : ℝ) ≤ 2)
  rw [hball] at hg
  have hlin : 4 / h + 2 ≤ 6 / h := by
    apply (le_div_iff₀ hh).mpr
    have heq : (4 / h + 2) * h = 4 + 2 * h := by field_simp
    rw [heq]
    linarith
  calc
    _ ≤ (4 / h + 2) ^ 2 := by norm_num only [show (2 : ℝ) * 2 = 4 by norm_num] at hg; exact hg
    _ ≤ (6 / h) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr hlin
    _ = _ := by rw [Real.rpow_neg hh.le, Real.rpow_ofNat]; field_simp; ring

/-- Mesoscopic occupied counts control every original prefix, and the
entire reverse population. The constants for the missing fine scales
depend only on the fixed original block length. -/
theorem complete {ρ ε ν ζ σ : ℝ} (N n : ℕ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hζ : 0 ≤ ζ)
    (hscale : mesh N n ≤ ρ / 4)
    (hnear : (2 : ℝ) ^ N * ρ ^ (1 - ζ) ≤ 1)
    (hcoarse : 36 * ρ ^ (ε - 2 * ζ) ≤ 1)
    (hfine : (400 * ((2 : ℝ) ^ N) ^ 2) * ρ ^ (ε - ν) ≤ 1)
    (S : Finset Plane) (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (hmeso : ∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → mesh N k ≤ ρ ^ ζ →
      ((S.image (grid (mesh N k))).card : ℝ) ≤ ρ ^ (-ν) * (mesh N k) ^ (-σ)) :
    (S.card : ℝ) ≤ ρ ^ (-ε) * ρ ^ (-σ) ∧
      ∀ k : ℕ, k ≤ n → ((S.image (grid (mesh N k))).card : ℝ) ≤
        ρ ^ (-ε) * (mesh N k) ^ (-σ) := by
  classical
  have hcoef {C x : ℝ} (h : C * ρ ^ (ε - x) ≤ 1) :
      C * ρ ^ (-x) ≤ ρ ^ (-ε) := by
    have hp : ρ ^ (-x) = ρ ^ (ε - x) * ρ ^ (-ε) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    rw [hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (one_mul _)
  have hbottom : mesh N n ≤ ρ := hscale.trans (by linarith)
  obtain ⟨j, _, hjn, hρj, hjρ⟩ := exists_mesh_near N 0 n (by omega) ρ hbottom
    (by simpa only [mesh, Nat.mul_zero, pow_zero, div_one] using hρ1.le)
  have hj : 0 < mesh N j := mesh_pos N j
  have hjζ : mesh N j ≤ ρ ^ ζ := by
    have hp : (2 : ℝ) ^ N * ρ =
        ((2 : ℝ) ^ N * ρ ^ (1 - ζ)) * ρ ^ ζ := by
      rw [mul_assoc, ← Real.rpow_add hρ, show 1 - ζ + ζ = 1 by ring, Real.rpow_one]
    calc
      _ ≤ (2 : ℝ) ^ N * ρ := hjρ
      _ = _ := hp
      _ ≤ 1 * ρ ^ ζ := mul_le_mul_of_nonneg_right hnear (by positivity)
      _ = _ := one_mul _
  have hcard : (S.card : ℝ) ≤ ρ ^ (-ε) * ρ ^ (-σ) := by
    have hm := hmeso j hjn hρj hjζ
    have hp : (mesh N j) ^ (-σ) ≤ ρ ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hρ hρj (by linarith)
    calc
      _ ≤ (400 * ((2 : ℝ) ^ N) ^ 2) * (S.image (grid (mesh N j))).card :=
        card_le_coarse_cells hρ hρj hjρ S hsep
      _ ≤ (400 * ((2 : ℝ) ^ N) ^ 2) * (ρ ^ (-ν) * ρ ^ (-σ)) :=
        mul_le_mul_of_nonneg_left
          (hm.trans (mul_le_mul_of_nonneg_left hp (by positivity))) (by positivity)
      _ = ((400 * ((2 : ℝ) ^ N) ^ 2) * ρ ^ (-ν)) * ρ ^ (-σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef hfine) (by positivity)
  refine ⟨hcard, ?_⟩
  intro k hkn
  have hk := mesh_pos N k
  by_cases hlo : mesh N k < ρ
  · exact (Nat.cast_le.mpr card_image_le).trans (hcard.trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hk hlo.le (by linarith)) (by positivity)))
  by_cases hhi : mesh N k ≤ ρ ^ ζ
  · have hν : ρ ^ (-ν) ≤ ρ ^ (-ε) := by
      have hC : 1 ≤ 400 * ((2 : ℝ) ^ N) ^ 2 := by
        have hB : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
        nlinarith
      have h := hcoef hfine
      exact (le_mul_of_one_le_left (by positivity) hC).trans h
    exact (hmeso k hkn (le_of_not_gt hlo) hhi).trans
      (mul_le_mul_of_nonneg_right hν (by positivity))
  · have hk1 : mesh N k ≤ 1 := by
      simpa only [mesh, Nat.mul_zero, pow_zero, div_one] using
        (mesh_mono N (show 0 ≤ k by omega))
    have hpow : (mesh N k) ^ (σ - 2) ≤ ρ ^ (-2 * ζ) := by
      calc
        _ ≤ (ρ ^ ζ) ^ (σ - 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_not_ge hhi) (by linarith)
        _ = ρ ^ (ζ * (σ - 2)) := (Real.rpow_mul hρ.le _ _).symm
        _ ≤ ρ ^ (-2 * ζ) := by
          apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
          nlinarith
    calc
      _ ≤ 36 * (mesh N k) ^ (-2 : ℝ) := box_prefix_bound hk hk1 S hbox
      _ = (36 * (mesh N k) ^ (σ - 2)) * (mesh N k) ^ (-σ) := by
        rw [mul_assoc, ← Real.rpow_add hk]
        congr 2
        ring
      _ ≤ (36 * ρ ^ (-2 * ζ)) * (mesh N k) ^ (-σ) := by gcongr
      _ ≤ _ := by
        simpa only [neg_mul] using
          mul_le_mul_of_nonneg_right (hcoef hcoarse)
            (show 0 ≤ (mesh N k) ^ (-σ) by positivity)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReversePrefixCompletion
