import Submission.Obl.br3_weighted_integer_tree_inverse.Reduction
import Submission.Obl.br3_weighted_integer_tree_inverse.IntegerTree
import Submission.Obl.br3_asymmetric_energy_small_sum
import Submission.Obl.br3_regular_small_sum_tree_inverse

namespace Submission.Obl.br3_weighted_integer_tree_inverse

open Finset

/-- The two independent children yield the uniform-set inverse theorem. -/
theorem unweighted_inverse_from_children : UnweightedInverse := by
  intro σ hσ hσ1 m₀
  obtain ⟨M, hM⟩ := exists_regularization_block_threshold (σ / 4) (by positivity)
  obtain ⟨m, hm, hmm, η, hη, lc, hcore⟩ :=
    Submission.br3_regular_small_sum_tree_inverse (σ / 2) (by positivity)
      (by linarith) (max M m₀)
  let τ : ℝ := min η (σ / 4)
  have hτ : 0 < τ := lt_min hη (by positivity)
  have hτη : τ ≤ η := min_le_left _ _
  have hτσ : τ ≤ σ / 4 := min_le_right _ _
  obtain ⟨e, D, he, hD2, hbsg⟩ := Submission.br3_asymmetric_energy_small_sum τ hτ
  obtain ⟨ld, hld⟩ := exists_nat_gt D
  refine ⟨m, hm, (le_max_right M m₀).trans hmm, e, he, max lc ld, ?_⟩
  intro l hl X B hX hB hXbox hBbox hE
  let L : ℝ := (2 : ℝ) ^ (m * l)
  have hLD : D ≤ L := by
    have hlreal : (ld : ℝ) ≤ l := by exact_mod_cast ((le_max_right lc ld).trans hl)
    have hlml : l ≤ m * l := Nat.le_mul_of_pos_left l hm
    have hn : m * l ≤ 2 ^ (m * l) := Nat.lt_two_pow_self.le
    have hh : (l : ℝ) ≤ L := by
      change (l : ℝ) ≤ (2 : ℝ) ^ (m * l)
      exact_mod_cast hlml.trans hn
    linarith
  have hL1 : 1 ≤ L := by linarith [hD2]
  have hL0 : 0 < L := by linarith
  have hE' : L ^ (-e) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) := by
    simpa only [L, pow_scale_rpow] using hE
  obtain ⟨A, C, hAX, hCB, hA, hC, _hAret, hCret, hsum⟩ :=
    hbsg L hLD X B hX hB hXbox hBbox hE'
  obtain ⟨U, hUC, hU, hUret, hUreg⟩ := regularize_integer_second m l C hC
  have hblock : 2 * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ ((σ / 4) * m) :=
    hM m ((le_max_left M m₀).trans hmm)
  have hcost : (((2 * (m + 1)) ^ l : ℕ) : ℝ) ≤ L ^ (σ / 4) := by
    calc
      _ = (2 * ((m : ℝ) + 1)) ^ l := by norm_cast
      _ ≤ ((2 : ℝ) ^ ((σ / 4) * m)) ^ l := pow_le_pow_left₀ (by positivity) hblock l
      _ = L ^ (σ / 4) := by
        rw [pow_scale_rpow]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hUCcard : (C.card : ℝ) ≤ L ^ (σ / 4) * U.card := by
    have hh : (C.card : ℝ) ≤ (((2 * (m + 1)) ^ l : ℕ) : ℝ) * U.card := by
      exact_mod_cast hUret
    exact hh.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _))
  have hUcard : L ^ (-(σ / 4)) * C.card ≤ (U.card : ℝ) := by
    calc
      _ ≤ L ^ (-(σ / 4)) * (L ^ (σ / 4) * U.card) :=
        mul_le_mul_of_nonneg_left hUCcard (by positivity)
      _ = U.card := by rw [← mul_assoc, ← Real.rpow_add hL0]; simp
  have hsumU : (((A.product U).image (fun p => p.1 + p.2)).card : ℝ) ≤
      (2 : ℝ) ^ (η * (m * l)) * A.card := by
    have hsub : (A.product U).image (fun p => p.1 + p.2) ⊆
        (A.product C).image (fun p => p.1 + p.2) :=
      image_subset_image (product_subset_product (Subset.refl A) hUC)
    have hh : (((A.product U).image (fun p => p.1 + p.2)).card : ℝ) ≤
        ((A.product C).image (fun p => p.1 + p.2)).card := by
      exact_mod_cast card_le_card hsub
    apply hh.trans (hsum.trans _)
    rw [← pow_scale_rpow]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hL1 hτη) (Nat.cast_nonneg _)
  obtain ⟨T, hTU, hTcard, htree⟩ := hcore l ((le_max_left lc ld).trans hl)
    A U hA hU (fun x hx => hXbox x (hAX hx))
    (fun z hz => hBbox z (hCB (hUC hz)))
    (by
      intro k hk x hx y hy
      change (U.filter (fun z => integerLabel m l k z = integerLabel m l k x)).card =
        (U.filter (fun z => integerLabel m l k z = integerLabel m l k y)).card
      exact hUreg k hk x hx y hy) hsumU
  have hTcard' : L ^ (-(σ / 2)) * U.card ≤ (T.card : ℝ) := by
    simpa only [L, pow_scale_rpow] using hTcard
  have hUfromB : L ^ (-(σ / 4)) * (L ^ (-τ) * B.card) ≤ (U.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hCret (by positivity)).trans hUcard
  have hbudget : L ^ (-σ) ≤ L ^ (-(σ / 2)) * L ^ (-(σ / 4)) * L ^ (-τ) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hTret : L ^ (-σ) * B.card ≤ (T.card : ℝ) := by
    calc
      _ ≤ (L ^ (-(σ / 2)) * L ^ (-(σ / 4)) * L ^ (-τ)) * B.card :=
        mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)
      _ = L ^ (-(σ / 2)) * (L ^ (-(σ / 4)) * (L ^ (-τ) * B.card)) := by ring
      _ ≤ L ^ (-(σ / 2)) * U.card :=
        mul_le_mul_of_nonneg_left hUfromB (by positivity)
      _ ≤ T.card := hTcard'
  have htreeX : TreeCertificate (σ / 2) m l X T := by
    obtain ⟨s, J, hJ, hJcard, hbranch⟩ := htree
    refine ⟨s, J, hJ, hJcard.trans ?_, hbranch⟩
    exact_mod_cast card_le_card hAX
  refine ⟨T, hTU.trans (hUC.trans hCB), ?_, htreeX.mono (by linarith)⟩
  simpa only [L, pow_scale_rpow] using hTret

end Submission.Obl.br3_weighted_integer_tree_inverse
