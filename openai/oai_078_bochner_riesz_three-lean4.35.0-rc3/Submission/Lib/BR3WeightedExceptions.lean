import Mathlib
import Submission.Lib.BR3SparseDegrees.Finite
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

/-!
# Weighted exceptions from uniform subset exclusion

Adapted from: here:o157

Own finite selection proof by x0755. It isolates the weight-level argument
from WeightedDirections.lean, without any planar incidence hypotheses.
-/

namespace Submission.Lib.BR3WeightedExceptions

open scoped Classical BigOperators
open Finset

/-- If every nonempty sufficiently nonconcentrated tag subset contains a
good tag, then bad tags carry little ORIGINAL probability weight. No
lower atom weight or separation of the tag locations is required. -/
theorem exists_weighted_exception_parameters {ε p s : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ {ι : Type*} [DecidableEq ι] (B : Finset ι) (w ω : ι → ℝ) (Bad : ι → Prop),
        (B.card : ℝ) ≤ ρ ^ (-p) →
        (∀ k ∈ B, 0 ≤ ω k) → (∑ k ∈ B, ω k) ≤ 1 →
        (∀ z r : ℝ, ρ ≤ r → r ≤ 1 →
          (∑ k ∈ B.filter (fun k => |w k - z| ≤ r), ω k) ≤ ρ ^ (-η) * r ^ s) →
        (∀ V : Finset ι, V ⊆ B → V.Nonempty →
          (∀ z r : ℝ, ρ ≤ r → r ≤ 1 →
            ((V.filter (fun k => |w k - z| ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ s * V.card) →
          ∃ k ∈ V, ¬ Bad k) →
        (∑ k ∈ B.filter Bad, ω k) < ρ ^ η := by
  let η := min (ε / 8) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hεle : η ≤ ε / 8 := min_le_left _ _
  have hη1 : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨N, hNlarge⟩ := exists_nat_gt ((p + 1) / η)
  have hN : 0 < N := by
    have : (0 : ℝ) < N := (by positivity : (0 : ℝ) < (p + 1) / η).trans hNlarge
    exact_mod_cast this
  have hηN : p + 1 ≤ η * (N : ℝ) := by
    have hh := (div_lt_iff₀ hη).mp hNlarge
    nlinarith
  obtain ⟨D₁, hD₁, hsmall₁⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < 1 - η by linarith) (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨D₂, hD₂, hsmall₂⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < ε - 3 * η by linarith) (show (0 : ℝ) < 2 * N by positivity)
  refine ⟨η, min D₁ D₂, hη, lt_min hD₁ hD₂, ?_⟩
  intro ρ hρ hρD hρ1 ι _ B w ω Bad hBcap hω hωsum hωnc hno
  let A := B.filter Bad
  have hAB : A ⊆ B := filter_subset _ _
  by_contra hn
  have hbad : ρ ^ η ≤ ∑ k ∈ A, ω k := le_of_not_gt hn
  let a := ρ ^ η
  have ha : 0 < a := Real.rpow_pos_of_pos hρ _
  have ha1 : a < 1 := Real.rpow_lt_one hρ.le hρ1 hη
  let H := A.filter (fun k => a ^ N < ω k)
  have hHA : H ⊆ A := filter_subset _ _
  have hHB : H ⊆ B := hHA.trans hAB
  have hcut : a ^ N * (A.card : ℝ) ≤ ρ := by
    have hpow : a ^ N ≤ ρ ^ (p + 1) := by
      calc a ^ N = ρ ^ (η * (N : ℝ)) := by rw [Real.rpow_mul hρ.le, Real.rpow_natCast]
           _ ≤ ρ ^ (p + 1) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hηN
    calc
      a ^ N * (A.card : ℝ) ≤ ρ ^ (p + 1) * ρ ^ (-p) :=
        mul_le_mul hpow ((Nat.cast_le.mpr (card_le_card hAB)).trans hBcap)
          (Nat.cast_nonneg _) (by positivity)
      _ = ρ := by rw [← Real.rpow_add hρ, show p + 1 + -p = 1 by ring, Real.rpow_one]
  have hρhalf : ρ ≤ ρ ^ η / 2 := by
    have hh := hsmall₁ ρ hρ (hρD.trans_le (min_le_left _ _))
    have heq : ρ = ρ ^ (1 - η) * ρ ^ η := by rw [← Real.rpow_add hρ]; norm_num
    calc ρ = ρ ^ (1 - η) * ρ ^ η := heq
         _ ≤ (1 / 2) * ρ ^ η := mul_le_mul_of_nonneg_right (by linarith only [hh]) (by positivity)
         _ = _ := by ring
  have hHmass : ρ ^ η / 2 ≤ ∑ k ∈ H, ω k := by
    have hlow : (∑ k ∈ A \ H, ω k) ≤ a ^ N * A.card := by
      calc
        _ ≤ ∑ _k ∈ A \ H, a ^ N := by
          apply sum_le_sum
          intro k hk
          obtain ⟨hkA, hkH⟩ := mem_sdiff.mp hk
          exact le_of_not_gt (fun ht => hkH (mem_filter.mpr ⟨hkA, ht⟩))
        _ = a ^ N * (A \ H).card := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card sdiff_subset)) (pow_nonneg ha.le N)
    have hpart : (∑ k ∈ A, ω k) = (∑ k ∈ H, ω k) + ∑ k ∈ A \ H, ω k := by
      simpa only [add_comm] using (sum_sdiff hHA (f := ω)).symm
    linarith only [hbad, hlow, hpart, hcut, hρhalf]
  have hωone (k : ι) (hk : k ∈ B) : ω k ≤ 1 :=
    (single_le_sum hω hk).trans hωsum
  obtain ⟨j, V, hVH, hVlevel, hlevel⟩ := Submission.Lib.BR3SparseDegrees.select_weight_level
    H ω ω ha ha1 hN (fun k hk => ⟨(mem_filter.mp hk).2, hωone k (hHB hk)⟩)
  have hVB : V ⊆ B := hVH.trans hHB
  let w₀ := a ^ j.val
  have hw₀ : 0 < w₀ := pow_pos ha _
  have hVlo (k : ι) (hk : k ∈ V) : a * w₀ ≤ ω k := by
    have hh := (hVlevel k hk).1.le
    simpa only [pow_succ, mul_comm, w₀] using hh
  have hVhi (k : ι) (hk : k ∈ V) : ω k ≤ w₀ := (hVlevel k hk).2
  have hVmass : (∑ k ∈ V, ω k) ≤ w₀ * V.card := by
    calc _ ≤ ∑ _k ∈ V, w₀ := sum_le_sum hVhi
         _ = _ := by simp [mul_comm]
  have hlarge : ρ ^ η ≤ 2 * N * (w₀ * V.card) := by
    have hh := mul_le_mul_of_nonneg_left hVmass (Nat.cast_nonneg N : (0 : ℝ) ≤ _)
    linarith
  have hVpos : (0 : ℝ) < V.card := by
    by_contra hh
    have hz : (V.card : ℝ) = 0 := le_antisymm (le_of_not_gt hh) (Nat.cast_nonneg _)
    rw [hz, mul_zero, mul_zero] at hlarge
    exact (not_le_of_gt (Real.rpow_pos_of_pos hρ η)) hlarge
  have hV : V.Nonempty := card_pos.mp (by exact_mod_cast hVpos)
  have hfactor : (2 * (N : ℝ)) * ρ ^ (-3 * η) ≤ ρ ^ (-ε) := by
    have hh := hsmall₂ ρ hρ (hρD.trans_le (min_le_right _ _))
    calc
      _ = ((2 * (N : ℝ)) * ρ ^ (ε - 3 * η)) * ρ ^ (-ε) := by
        have heq : ρ ^ (ε - 3 * η) * ρ ^ (-ε) = ρ ^ (-3 * η) := by
          rw [← Real.rpow_add hρ]
          congr 1
          ring
        calc
          _ = (2 * (N : ℝ)) * (ρ ^ (ε - 3 * η) * ρ ^ (-ε)) := by rw [heq]
          _ = _ := by ring
      _ ≤ 1 * ρ ^ (-ε) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := one_mul _
  have hVnc : ∀ z r : ℝ, ρ ≤ r → r ≤ 1 →
      ((V.filter (fun k => |w k - z| ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ s * V.card := by
    intro z r hρr hr1
    have hr : 0 < r := hρ.trans_le hρr
    have hcount : (a * w₀) * ((V.filter (fun k => |w k - z| ≤ r)).card : ℝ) ≤
        ρ ^ (-η) * r ^ s := by
      calc
        _ = ∑ _k ∈ V.filter (fun k => |w k - z| ≤ r), a * w₀ := by simp [mul_comm]
        _ ≤ ∑ k ∈ V.filter (fun k => |w k - z| ≤ r), ω k :=
          sum_le_sum (fun k hk => hVlo k (mem_filter.mp hk).1)
        _ ≤ ∑ k ∈ B.filter (fun k => |w k - z| ≤ r), ω k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hVB)
            (fun k hk _ => hω k (mem_filter.mp hk).1)
        _ ≤ _ := hωnc z r hρr hr1
    have hnorm : ρ ^ (-η) ≤ (a * w₀) * ((2 * (N : ℝ)) * ρ ^ (-3 * η) * V.card) := by
      have hh := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hρ.le (-2 * η))
      have heq : ρ ^ (-2 * η) * ρ ^ η = ρ ^ (-η) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [heq] at hh
      have heq' : ρ ^ η * ρ ^ (-3 * η) = ρ ^ (-2 * η) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      calc
        ρ ^ (-η) ≤ ρ ^ (-2 * η) * (2 * N * (w₀ * V.card)) := hh
        _ = (ρ ^ η * ρ ^ (-3 * η)) * (2 * N * (w₀ * V.card)) := by rw [heq']
        _ = _ := by dsimp only [a]; ring
    have hcount' : ((V.filter (fun k => |w k - z| ≤ r)).card : ℝ) ≤
        ((2 * (N : ℝ)) * ρ ^ (-3 * η)) * r ^ s * V.card := by
      apply (mul_le_mul_iff_right₀ (mul_pos ha hw₀)).mp
      calc
        (a * w₀) * _ ≤ ρ ^ (-η) * r ^ s := hcount
        _ ≤ ((a * w₀) * ((2 * (N : ℝ)) * ρ ^ (-3 * η) * V.card)) * r ^ s :=
          mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg hr.le _)
        _ = _ := by ring
    exact hcount'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hr.le _)) (Nat.cast_nonneg _))
  obtain ⟨k, hk, hgood⟩ := hno V hVB hV hVnc
  exact hgood (mem_filter.mp (hHA (hVH hk))).2

end Submission.Lib.BR3WeightedExceptions
