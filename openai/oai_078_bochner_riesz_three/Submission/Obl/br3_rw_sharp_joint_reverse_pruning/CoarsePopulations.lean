/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/CoarsePopulations.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridRepresentatives
import Submission.Obl.br3_rw_critical_endpoint.Coarse

/-!
# Actual coarse representatives of exact population classes

The accepted endpoint cell-counting lemmas are applied with a dyadic lower
bound on the exact population. This costs a factor two, and no logarithm
of the total population.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Nonconcentrated)

/-- The counting form of the normalized ball bound extends beyond radius one
with its existing constant. -/
theorem count_frostman_all_radii {E : Type*} [PseudoMetricSpace E]
    {δ d A : ℝ} (S : Finset E) (hA : 1 ≤ A) (hd : 0 ≤ d)
    (hF : Nonconcentrated δ d A S) (z : E) (r : ℝ) (hr : δ ≤ r) :
    ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * S.card := by
  classical
  by_cases hr1 : r ≤ 1
  · exact hF z r hr hr1
  · have hpow : 1 ≤ r ^ d := Real.one_le_rpow (le_of_not_ge hr1) hd
    have hcoef : 1 ≤ A * r ^ d := one_le_mul_of_one_le_of_one_le hA hpow
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg S.card))

/-- Exact cell populations give an absolute Frostman bound for any selected
coarse representatives, relative to the original occupied-cell count. -/
theorem coarse_rep_ball_le {δ h A d : ℝ} {p : ℕ}
    (hδ : 0 < δ) (hδh : δ ≤ h) (hA : 0 ≤ A) (_hd : 0 ≤ d) (hd2 : d ≤ 2)
    (S : Finset Plane) (hp : 0 < p)
    (hpop : ∀ c ∈ S.image (grid h), (S.filter (fun x => grid h x = c)).card = p)
    (hF : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * S.card)
    (C : Finset (ℤ × ℤ)) (hC : C ⊆ S.image (grid h))
    (rep : ℤ × ℤ → Plane) (hrep : ∀ c ∈ C, grid h (rep c) = c)
    (z : Plane) (r : ℝ) (hr : 2 * h ≤ r) :
    (((C.image rep).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      8 * A * r ^ d * (S.image (grid h)).card := by
  classical
  have hh : 0 < h := hδ.trans_le hδh
  have hr0 : 0 < r := by linarith
  let k := Nat.log 2 p
  have hpl : 2 ^ k ≤ p := Nat.pow_log_le_self 2 hp.ne'
  have hpu : p ≤ 2 * 2 ^ k := by
    have hu := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p).le
    simpa only [pow_succ, Nat.mul_comm] using hu
  have hScard : S.card = (S.image (grid h)).card * p := by
    calc
      _ = ∑ c ∈ S.image (grid h), (S.filter (fun x => grid h x = c)).card :=
        card_eq_sum_card_image (grid h) S
      _ = ∑ _c ∈ S.image (grid h), p := sum_congr rfl hpop
      _ = _ := by simp
  have hScap : (S.card : ℝ) ≤
      2 * (2 : ℝ) ^ k * (S.image (grid h)).card := by
    rw [hScard, Nat.cast_mul]
    have hp' : (p : ℝ) ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast hpu
    calc
      _ ≤ ((S.image (grid h)).card : ℝ) * (2 * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg _)
      _ = _ := by ring
  have hnear := Submission.Obl.br3_rw_critical_endpoint.Boot.cells_near_card hh
    (fun c hc => (hpop c (hC hc)) ▸ hpl) rep hrep z hr
  have hpow : (2 * r) ^ d ≤ 4 * r ^ d := by
    rw [Real.mul_rpow (by norm_num) hr0.le]
    exact mul_le_mul_of_nonneg_right
      (Submission.Obl.br3_rw_critical_endpoint.Boot.two_rpow_le hd2)
      (Real.rpow_nonneg hr0.le _)
  have hmul : ((C.filter (fun c => dist (rep c) z ≤ r)).card : ℝ) * (2 : ℝ) ^ k ≤
      (8 * A * r ^ d * (S.image (grid h)).card) * (2 : ℝ) ^ k := by
    calc
      _ ≤ ((S.filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := hnear
      _ ≤ A * (2 * r) ^ d * S.card := hF z _ (by linarith)
      _ ≤ A * (4 * r ^ d) *
          (2 * (2 : ℝ) ^ k * (S.image (grid h)).card) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hScap
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcount := le_of_mul_le_mul_right hmul (by positivity : 0 < (2 : ℝ) ^ k)
  exact (Submission.Obl.br3_rw_critical_endpoint.Boot.card_filter_image_le rep z r).trans hcount

/-- If a retained representative class has at least a fixed fraction of the
occupied cells, its normalized coarse Frostman bound loses that same factor. -/
theorem coarse_rep_nonconcentrated {δ h A d L : ℝ} {p : ℕ}
    (hδ : 0 < δ) (hδh : δ ≤ h) (hA : 0 ≤ A) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (S : Finset Plane) (hp : 0 < p)
    (hpop : ∀ c ∈ S.image (grid h), (S.filter (fun x => grid h x = c)).card = p)
    (hF : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * S.card)
    (C : Finset (ℤ × ℤ)) (hC : C ⊆ S.image (grid h))
    (rep : ℤ × ℤ → Plane) (hrep : ∀ c ∈ C, grid h (rep c) = c)
    (hretain : ((S.image (grid h)).card : ℝ) ≤ L * C.card) :
    Nonconcentrated (3 * h) d (8 * A * L) (C.image rep) := by
  classical
  intro z r hr _
  have hh : 0 < h := hδ.trans_le hδh
  have hr0 : 0 < r := by linarith
  have hcard := Submission.Obl.br3_rw_critical_endpoint.Boot.card_image_rep rep hrep
  calc
    _ ≤ 8 * A * r ^ d * (S.image (grid h)).card :=
      coarse_rep_ball_le hδ hδh hA hd hd2 S hp hpop hF C hC rep hrep z r (by linarith)
    _ ≤ 8 * A * r ^ d * (L * C.card) :=
      mul_le_mul_of_nonneg_left hretain (by positivity)
    _ = (8 * A * L) * r ^ d * (C.image rep).card := by rw [hcard]; ring

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
