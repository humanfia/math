/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/GlobalCosts.lean.
Only module and namespace paths changed for this shared library.
-/
import Submission.Lib.BR3CoherentSampling.ThinningMoments

namespace Submission.Lib.BR3CoherentSampling.GlobalCosts

open Finset
open Submission.Lib.BR3AffineGain.SamplingCore
open ThinningMoments

variable {Y I : Type*} [DecidableEq I]

noncomputable def coverCost (U : Finset Y) (q : ℕ → Y → I) (n : ℕ) (r : ℝ)
    (W : Finset (ℕ × I)) : ℝ :=
  ∑ k ∈ range (n + 1), r ^ k * (((retained U q k W).image (q k)).card : ℝ)

noncomputable def penalty (U : Finset Y) (q : ℕ → Y → I) (n : ℕ)
    (p a C B : ℝ) (W : Finset (ℕ × I)) : ℝ :=
  ((retained U q n W).card : ℝ) / (64 * C * (p ^ n * U.card)) +
    coverCost U q n (a / p) W / (64 * C * B * (n + 1))

theorem coverCost_nonneg (U : Finset Y) (q : ℕ → Y → I) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (W : Finset (ℕ × I)) :
    0 ≤ coverCost U q n r W :=
  sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hr k) (Nat.cast_nonneg _))

theorem penalty_nonneg (U : Finset Y) (q : ℕ → Y → I) (n : ℕ)
    {p a C B : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (W : Finset (ℕ × I)) : 0 ≤ penalty U q n p a C B W := by
  unfold penalty
  exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (div_nonneg (coverCost_nonneg U q n (div_nonneg ha hp) W) (by positivity))

/-- Expected occupied prefixes obey the target-dimensional covering budget
at every level simultaneously under one summed cost. -/
theorem expected_coverCost_le (U : Finset Y) (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) (G : Finset (ℕ × I))
    (hG : ∀ y ∈ U, PrefixPaths.path q n y ⊆ G)
    {p a B : ℝ} (hp : 0 < p)
    (hcover : ∀ k, k ≤ n → ((U.image (q k)).card : ℝ) * a ^ k ≤ B) :
    (∑ W ∈ G.powerset, weight G p W * coverCost U q n (a / p) W) ≤
      B * (n + 1) := by
  unfold coverCost
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range (n + 1), (a / p) ^ k *
        (∑ W ∈ G.powerset, weight G p W *
          (((retained U q k W).image (q k)).card : ℝ)) := by
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      ring
    _ = ∑ k ∈ range (n + 1), a ^ k * ((U.image (q k)).card : ℝ) := by
      apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := mem_range.mp hk; omega
      have hh := PrefixPaths.expected_prefix_cover U q hnest G k
        (fun y hy => (PrefixPaths.path_mono q hkn y).trans (hG y hy)) p
      change _ * (∑ W ∈ G.powerset, weight G p W *
        (((U.filter (fun y => PrefixPaths.path q k y ⊆ W)).image (q k)).card : ℝ)) = _
      rw [hh]
      have hpow : (a / p) ^ k * p ^ k = a ^ k := by
        rw [← mul_pow, div_mul_cancel₀ _ hp.ne']
      rw [← mul_assoc, hpow]
    _ ≤ ∑ _k ∈ range (n + 1), B := by
      apply sum_le_sum
      intro k hk
      simpa only [mul_comm] using hcover k (by have := mem_range.mp hk; omega)
    _ = _ := by simp; ring

/-- A cost at the required expectation threshold controls both the total
retained union and all its prefix covers. -/
theorem expected_penalty_le (U : Finset Y) (hU : U.Nonempty) (q : ℕ → Y → I)
    (hnest : ∀ k l, k ≤ l → ∀ y z, q l y = q l z → q k y = q k z)
    (n : ℕ) (G : Finset (ℕ × I))
    (hG : ∀ y ∈ U, PrefixPaths.path q n y ⊆ G)
    {p a C B : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hC : 0 < C) (hB : 0 < B)
    (hcover : ∀ k, k ≤ n → ((U.image (q k)).card : ℝ) * a ^ k ≤ B) :
    32 * C * (∑ W ∈ G.powerset, weight G p W * penalty U q n p a C B W) ≤ 1 := by
  have hUpos : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hμ : 0 < p ^ n * (U.card : ℝ) := mul_pos (pow_pos hp _) hUpos
  have hden : 0 < 64 * C * B * (n + 1 : ℝ) := by positivity
  have hcov := expected_coverCost_le U q hnest n G hG hp hcover
  have hunion : (∑ W ∈ G.powerset, weight G p W *
      (((retained U q n W).card : ℝ) / (64 * C * (p ^ n * U.card)))) = 1 / (64 * C) := by
    simp only [← mul_div_assoc, ← sum_div]
    rw [expected_retained_card G U q n hG p]
    field_simp
  have hcost : (∑ W ∈ G.powerset, weight G p W *
      (coverCost U q n (a / p) W / (64 * C * B * (n + 1)))) ≤ 1 / (64 * C) := by
    simp only [← mul_div_assoc, ← sum_div]
    apply (div_le_iff₀ hden).mpr
    have heq : (1 / (64 * C)) * (64 * C * B * (n + 1)) = B * (n + 1 : ℝ) := by
      field_simp
    rw [heq]
    exact hcov
  have hsplit : (∑ W ∈ G.powerset, weight G p W * penalty U q n p a C B W) =
      (∑ W ∈ G.powerset, weight G p W *
        (((retained U q n W).card : ℝ) / (64 * C * (p ^ n * U.card)))) +
      (∑ W ∈ G.powerset, weight G p W *
        (coverCost U q n (a / p) W / (64 * C * B * (n + 1)))) := by
    simp only [penalty, mul_add, sum_add_distrib]
  rw [hsplit, hunion]
  calc
    _ ≤ 32 * C * (1 / (64 * C) + 1 / (64 * C)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcost]) (by positivity)
    _ = 1 := by field_simp; ring

theorem union_bound_of_penalty (U : Finset Y) (hU : U.Nonempty)
    (q : ℕ → Y → I) (n : ℕ) {p a C B : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hC : 0 < C) (hB : 0 < B)
    (W : Finset (ℕ × I)) (hpen : penalty U q n p a C B W < 1) :
    ((retained U q n W).card : ℝ) ≤ 64 * C * (p ^ n * U.card) := by
  have hμ : 0 < p ^ n * (U.card : ℝ) :=
    mul_pos (pow_pos hp _) (Nat.cast_pos.mpr hU.card_pos)
  have hcost : 0 ≤ coverCost U q n (a / p) W / (64 * C * B * (n + 1)) :=
    div_nonneg (coverCost_nonneg U q n (div_nonneg ha hp.le) W) (by positivity)
  have hsmall : ((retained U q n W).card : ℝ) / (64 * C * (p ^ n * U.card)) < 1 := by
    unfold penalty at hpen
    linarith
  have hh := (div_lt_iff₀ (show 0 < 64 * C * (p ^ n * (U.card : ℝ)) by positivity)).mp hsmall
  simpa only [one_mul] using hh.le

theorem cover_bound_of_penalty (U : Finset Y) (q : ℕ → Y → I) (n : ℕ)
    {p a C B : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hC : 0 < C) (hB : 0 < B)
    (W : Finset (ℕ × I)) (hpen : penalty U q n p a C B W < 1)
    {k : ℕ} (hkn : k ≤ n) :
    (((retained U q k W).image (q k)).card : ℝ) * (a / p) ^ k ≤
      64 * C * B * (n + 1) := by
  have hu : 0 ≤ ((retained U q n W).card : ℝ) / (64 * C * (p ^ n * U.card)) :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hsmall : coverCost U q n (a / p) W / (64 * C * B * (n + 1)) < 1 := by
    unfold penalty at hpen
    linarith
  have htotal := (div_lt_iff₀ (show 0 < 64 * C * B * (n + 1 : ℝ) by positivity)).mp hsmall
  have hterm := single_le_sum (s := range (n + 1))
    (f := fun j => (a / p) ^ j * (((retained U q j W).image (q j)).card : ℝ))
    (fun j _ => mul_nonneg (pow_nonneg (div_nonneg ha hp.le) _) (Nat.cast_nonneg _))
    (mem_range.mpr (by omega : k < n + 1))
  have hterm' : (((retained U q k W).image (q k)).card : ℝ) * (a / p) ^ k ≤
      coverCost U q n (a / p) W := by simpa only [coverCost, mul_comm] using hterm
  exact hterm'.trans (by simpa only [one_mul] using htotal.le)

end Submission.Lib.BR3CoherentSampling.GlobalCosts
