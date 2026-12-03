import Mathlib

private lemma putnam_2018_b2_weighted_identity (n : ℕ) (z : ℂ) :
    (1 - z) * (∑ i ∈ Finset.range n, (n - i : ℂ) * z ^ i) =
      (n : ℂ) - ∑ i ∈ Finset.range n, z ^ (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ]
      have hsplit :
          (∑ i ∈ Finset.range n, (((n + 1 : ℕ) : ℂ) - (i : ℂ)) * z ^ i) =
            (∑ i ∈ Finset.range n, ((n : ℂ) - (i : ℂ)) * z ^ i) +
              ∑ i ∈ Finset.range n, z ^ i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i hi
        norm_num [Nat.cast_add]
        ring
      rw [hsplit]
      rw [mul_add, mul_add]
      rw [ih]
      rw [mul_neg_geom_sum]
      simp [pow_succ']
      ring_nf

private lemma putnam_2018_b2_re_lt_one_of_norm_le_one_ne_one {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hzne : z ≠ 1) : z.re < 1 := by
  have hzrele : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  refine lt_of_le_of_ne hzrele ?_
  intro hre
  apply hzne
  have hone_le_norm : (1 : ℝ) ≤ ‖z‖ := by
    simpa [hre] using (Complex.re_le_norm z)
  have hnorm : ‖z‖ = 1 := le_antisymm hz hone_le_norm
  have habs : |z.re| = ‖z‖ := by
    rw [hre, hnorm]
    norm_num
  have him : z.im = 0 := (Complex.abs_re_eq_norm).1 habs
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma putnam_2018_b2_pow_re_le_one_of_norm_le_one {z : ℂ}
    (hz : ‖z‖ ≤ 1) (k : ℕ) : (z ^ k).re ≤ 1 := by
  calc
    (z ^ k).re ≤ ‖z ^ k‖ := Complex.re_le_norm _
    _ = ‖z‖ ^ k := norm_pow z k
    _ ≤ 1 := pow_le_one₀ (norm_nonneg z) hz

private lemma putnam_2018_b2_sum_powers_ne_nat {n : ℕ} (hn : n > 0) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hzne : z ≠ 1) :
    (∑ i ∈ Finset.range n, z ^ (i + 1)) ≠ (n : ℂ) := by
  intro hsum_eq
  have hre_eq : ∑ i ∈ Finset.range n, (z ^ (i + 1)).re = (n : ℝ) := by
    have := congrArg Complex.re hsum_eq
    simpa using this
  have hle : ∀ i ∈ Finset.range n, (z ^ (i + 1)).re ≤ (1 : ℝ) := by
    intro i hi
    exact putnam_2018_b2_pow_re_le_one_of_norm_le_one hz (i + 1)
  have hlt : ∃ i ∈ Finset.range n, (z ^ (i + 1)).re < (1 : ℝ) := by
    refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
    simpa using putnam_2018_b2_re_lt_one_of_norm_le_one_ne_one hz hzne
  have hsum_lt :
      ∑ i ∈ Finset.range n, (z ^ (i + 1)).re < ∑ i ∈ Finset.range n, (1 : ℝ) :=
    Finset.sum_lt_sum hle hlt
  have hconst : (∑ i ∈ Finset.range n, (1 : ℝ)) = (n : ℝ) := by simp
  linarith

private lemma putnam_2018_b2_at_one_ne_zero (n : ℕ) (hn : n > 0) :
    (∑ i ∈ Finset.range n, (n - i : ℂ) * (1 : ℂ) ^ i) ≠ 0 := by
  intro hzero
  have hre_zero : (∑ i ∈ Finset.range n, (n - i : ℂ) * (1 : ℂ) ^ i).re = 0 := by
    simpa using congrArg Complex.re hzero
  have hcoef_nonneg : ∀ i ∈ Finset.range n, 0 ≤ (n : ℝ) - (i : ℝ) := by
    intro i hi
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi)))
  have hsum_pos : 0 < ∑ i ∈ Finset.range n, ((n : ℝ) - (i : ℝ)) := by
    refine Finset.sum_pos' hcoef_nonneg ?_
    refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
    simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  have hre_pos : 0 < (∑ i ∈ Finset.range n, (n - i : ℂ) * (1 : ℂ) ^ i).re := by
    simpa using hsum_pos
  linarith

/--
Let $n$ be a positive integer, and let $f_n(z) = n + (n-1)z + (n-2)z^2 + \cdots + z^{n-1}$. Prove that $f_n$ has no roots in the closed unit disk $\{z \in \mathbb{C}: |z| \leq 1\}$.
-/
theorem putnam_2018_b2
(n : ℕ)
(hn : n > 0)
(f : ℕ → ℂ → ℂ)
(hf : ∀ z : ℂ, f n z = ∑ i ∈ Finset.range n, (n - i) * z^i)
: ∀ z : ℂ, ‖z‖ ≤ 1 → f n z ≠ 0 :=
by
  intro z hz hroot
  have hSzero : (∑ i ∈ Finset.range n, (n - i : ℂ) * z ^ i) = 0 := by
    simpa [hf z] using hroot
  have hsubzero : (n : ℂ) - ∑ i ∈ Finset.range n, z ^ (i + 1) = 0 := by
    simpa [hSzero] using (putnam_2018_b2_weighted_identity n z).symm
  have hsum_eq : (∑ i ∈ Finset.range n, z ^ (i + 1)) = (n : ℂ) :=
    (sub_eq_zero.mp hsubzero).symm
  by_cases hz1 : z = 1
  · subst z
    exact putnam_2018_b2_at_one_ne_zero n hn hSzero
  · exact putnam_2018_b2_sum_powers_ne_nat hn hz hz1 hsum_eq
