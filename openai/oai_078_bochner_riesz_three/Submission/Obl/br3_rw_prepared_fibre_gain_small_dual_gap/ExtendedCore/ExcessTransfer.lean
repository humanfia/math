-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/ExcessTransfer.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DenseRegularization
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PrefixConversion

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DenseRegularization

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior (binary_grid_card_mono)

/-- A prefix excess stays strictly above the desired smaller allowance
after retaining a fraction of a regular row and changing to any new block
length. The sparse cap puts the witness before the new terminal level.
Only the displayed fixed block factor has to be absorbed by the cutoff. -/
theorem excess_on_new_grid {ρ s η θ χ θ' : ℝ} {J n a p : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hs : 0 ≤ s) (hηθ : η ≤ θ)
    (hJ : 0 < J) (hscale : 1 / (2 : ℝ) ^ (J * n) ≤ ρ / 4)
    (S U : Finset Plane) (hUS : U ⊆ S) (hp : 0 < p)
    (hpop : ∀ b ∈ S.image (blockGrid 1 a),
      (S.filter (fun x => blockGrid 1 a x = b)).card = p)
    (hret : ρ ^ χ * S.card ≤ (U.card : ℝ))
    (hcap : (S.card : ℝ) ≤ ρ ^ (-s - η))
    (hexcess : ρ ^ (-θ) * ((2 : ℝ) ^ a) ^ s < ((S.image (blockGrid 1 a)).card : ℝ))
    (hbudget : ((2 : ℝ) ^ J) ^ s * ρ ^ (θ - χ - θ') ≤ 1) :
    ∃ j : ℕ, j ≤ n ∧
      ρ ^ (-θ') * ((2 : ℝ) ^ (J * j)) ^ s < ((U.image (blockGrid J j)).card : ℝ) := by
  classical
  have hbefore : a < J * n := by
    by_contra hnot
    have hna : J * n ≤ a := le_of_not_gt hnot
    have hpower : (1 / ρ) ≤ (2 : ℝ) ^ a := by
      have hbottom : 1 / ρ ≤ (2 : ℝ) ^ (J * n) := by
        apply (div_le_iff₀ hρ).mpr
        have hh := (div_le_iff₀ (show 0 < (2 : ℝ) ^ (J * n) by positivity)).mp hscale
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (J * n)]
      exact hbottom.trans (pow_le_pow_right₀ (by norm_num) hna)
    have hneg : (1 / ρ) ^ s = ρ ^ (-s) := by
      simp only [one_div, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]
    have hpow : ρ ^ (-s) ≤ ((2 : ℝ) ^ a) ^ s := by
      rw [← hneg]
      exact Real.rpow_le_rpow (by positivity) hpower hs
    have hcontr : ρ ^ (-θ - s) < ρ ^ (-s - η) := by
      calc
        _ = ρ ^ (-θ) * ρ ^ (-s) := by
          rw [show -θ - s = -θ + -s by ring, Real.rpow_add hρ]
        _ ≤ ρ ^ (-θ) * ((2 : ℝ) ^ a) ^ s :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ < ((S.image (blockGrid 1 a)).card : ℝ) := hexcess
        _ ≤ S.card := Nat.cast_le.mpr card_image_le
        _ ≤ _ := hcap
    exact (not_lt_of_ge (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))) hcontr
  let j := a / J + 1
  have hjn : j ≤ n := by
    have hh := (Nat.div_lt_iff_lt_mul hJ).mpr (by simpa only [Nat.mul_comm] using hbefore)
    dsimp [j]
    omega
  have hmod := Nat.mod_lt a hJ
  have hdiv := Nat.mod_add_div a J
  have haj : a ≤ J * j := by dsimp [j]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hja : J * j ≤ a + J := by dsimp [j]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hretain := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.occupied_cells_retained
    S U (blockGrid 1 a) hp hUS hpop hret
  have hnew : ((U.image (blockGrid 1 a)).card : ℝ) ≤
      (U.image (blockGrid J j)).card := by
    have hgrid : blockGrid 1 (J * j) = blockGrid J j := by
      funext x i
      simp only [blockGrid, Nat.one_mul]
    have hh := binary_grid_card_mono a (J * j) haj U
    rw [hgrid] at hh
    exact_mod_cast hh
  have hpowid : ρ ^ (θ - χ - θ') * ρ ^ (χ - θ) = ρ ^ (-θ') := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hcoef : ρ ^ (-θ') * ((2 : ℝ) ^ J) ^ s ≤ ρ ^ (χ - θ) := by
    calc
      _ = (((2 : ℝ) ^ J) ^ s * ρ ^ (θ - χ - θ')) * ρ ^ (χ - θ) := by
        rw [mul_assoc, hpowid]
        ring
      _ ≤ 1 * ρ ^ (χ - θ) := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := one_mul _
  have hpow : ((2 : ℝ) ^ (J * j)) ^ s ≤
      ((2 : ℝ) ^ J) ^ s * ((2 : ℝ) ^ a) ^ s := by
    calc
      _ ≤ ((2 : ℝ) ^ (a + J)) ^ s :=
        Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hja) hs
      _ = _ := by rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]; ring
  refine ⟨j, hjn, ?_⟩
  calc
    _ ≤ ρ ^ (-θ') * (((2 : ℝ) ^ J) ^ s * ((2 : ℝ) ^ a) ^ s) := by gcongr
    _ = (ρ ^ (-θ') * ((2 : ℝ) ^ J) ^ s) * ((2 : ℝ) ^ a) ^ s := by ring
    _ ≤ ρ ^ (χ - θ) * ((2 : ℝ) ^ a) ^ s := by gcongr
    _ = ρ ^ χ * (ρ ^ (-θ) * ((2 : ℝ) ^ a) ^ s) := by
      rw [sub_eq_add_neg, Real.rpow_add hρ]
      ring
    _ < ρ ^ χ * ((S.image (blockGrid 1 a)).card : ℝ) :=
      mul_lt_mul_of_pos_left hexcess (by positivity)
    _ ≤ ((U.image (blockGrid 1 a)).card : ℝ) := hretain
    _ ≤ _ := hnew

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DenseRegularization
