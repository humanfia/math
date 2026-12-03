import Mathlib
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsDeficits

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3Transport

/-- Selected nonnegative increments of a monotone sequence can lose at most its
first value. The index zero costs one selected increment. -/
theorem selected_increments_le (g : ℕ → ℝ) (hg : Monotone g) (hg0 : 0 ≤ g 0)
    (l : ℕ) (H : Finset ℕ) (hH : H ⊆ range l) (L : ℝ) (hL : 0 ≤ L)
    (hgood : ∀ j ∈ H, j ≠ 0 → L ≤ g j - g (j - 1)) :
    (H.card : ℝ) * L - L ≤ g l := by
  classical
  have htel (n : ℕ) :
      (∑ j ∈ range (n + 1), (g j - g (j - 1))) = g n - g 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hG : H.erase 0 ⊆ range (l + 1) :=
    (erase_subset 0 H).trans (hH.trans (range_mono (by omega)))
  have hcard : H.card ≤ (H.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ H
    · exact (card_erase_add_one h0).ge
    · simp [erase_eq_of_notMem h0]
  have hcardr : (H.card : ℝ) ≤ (H.erase 0).card + 1 := by exact_mod_cast hcard
  have hsum : ((H.erase 0).card : ℝ) * L ≤ g l := by
    calc
      _ = ∑ _j ∈ H.erase 0, L := by simp
      _ ≤ ∑ j ∈ H.erase 0, (g j - g (j - 1)) := by
        apply sum_le_sum
        intro j hj
        exact hgood j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
      _ ≤ ∑ j ∈ range (l + 1), (g j - g (j - 1)) := by
        apply sum_le_sum_of_subset_of_nonneg hG
        intro j _ _
        exact sub_nonneg.mpr (hg (Nat.sub_le j 1))
      _ = g l - g 0 := htel l
      _ ≤ g l := sub_le_self _ hg0
  nlinarith [mul_le_mul_of_nonneg_right hcardr hL]

/-- Lower bounds for the conditional digit entropies sum to a lower bound for the
terminal observation. -/
theorem entropy_ge_selected_increments {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (F : ℕ → Ω → A)
    (hnested : ∀ k j, k ≤ j → ∀ ω ω', F j ω' = F j ω → F k ω' = F k ω)
    (l : ℕ) (H : Finset ℕ) (hH : H ⊆ range l) (L : ℝ) (hL : 0 ≤ L)
    (hgood : ∀ j ∈ H, j ≠ 0 → L ≤ Obs.condEnt P (F j) (F (j - 1))) :
    (H.card : ℝ) * L - L ≤ Obs.ent P (F l) := by
  apply selected_increments_le (fun k => Obs.ent P (F k))
      (fun k j hkj => Obs.ent_le_of_factor hP (F j) (F k) (hnested k j hkj))
      (Obs.ent_nonneg hP hP1 (F 0)) l H hH L hL
  intro j hj hj0
  have h := hgood j hj hj0
  rwa [obs_nested_increment P (F j) (F (j - 1)) (hnested _ _ (Nat.sub_le j 1))] at h

/-- A lower bound for a fine-minus-coarse entropy difference on every positive
conditioning fiber is also a lower bound for the unconditional digit entropy. -/
theorem conditional_increment_ge {Ω A B Q : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq Q]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (fine : Ω → A) (coarse : Ω → B) (tag : Ω → Q) (a : ℝ)
    (hfiber : ∀ q ∈ univ.image tag, 0 < fiberMass P tag q →
      a ≤ Obs.ent (Obs.condLaw P tag q) fine -
        Obs.ent (Obs.condLaw P tag q) coarse) :
    a ≤ Obs.condEnt P fine coarse := by
  have havg : a ≤ Obs.condEnt P fine tag - Obs.condEnt P coarse tag := by
    rw [Obs.condEnt_eq_sum_condLaw hP fine tag,
      Obs.condEnt_eq_sum_condLaw hP coarse tag, ← sum_sub_distrib]
    calc
      a = ∑ q ∈ univ.image tag, fiberMass P tag q * a := by
        rw [← sum_mul, sum_fiberMass, hP1, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        have hmass := fiberMass_nonneg P tag hP q
        rcases hmass.eq_or_lt with hzero | hpos
        · simp [← hzero]
        · simpa only [mul_sub] using mul_le_mul_of_nonneg_left (hfiber q hq hpos) hpos.le
  exact havg.trans (Obs.condEnt_sub_condEnt_le hP hP1 tag coarse fine)

end Submission.Obl.br3_regular_iterated_sumset_saturation
