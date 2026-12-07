import Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.TableScores

/-!
# Mixtures of tables with disjoint row supports

If each table `q j` (a probability table when `p j > 0`) lives on the rows of class `j`
and has its own columns, the mixture `p j * q j` on the disjoint union of the columns has
score `H(p) + Σ_j p_j score(q j)`: rows and columns both determine the class.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut

open scoped BigOperators

section Mixture

variable {I ι : Type*} [Fintype I] [Fintype ι] [DecidableEq ι]
  {k : ι → Type*} [∀ j, Fintype (k j)]

/-- The mixture table on the disjoint union of the column types. -/
def mixTable (p : ι → ℝ) (q : (j : ι) → I → k j → ℝ) (i : I) (σ : Σ j, k j) : ℝ :=
  p σ.1 * q σ.1 i σ.2

theorem negMulLog_mul' (x y : ℝ) :
    Real.negMulLog (x * y) = y * Real.negMulLog x + x * Real.negMulLog y := by
  unfold Real.negMulLog
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]
  ring

/-- **Mixture identity.** -/
theorem tablePacketScore_mixture (cell : I → ι) (p : ι → ℝ) (q : (j : ι) → I → k j → ℝ)
    (m : I → ℝ) (w : (j : ι) → k j → ℝ) (ℓ : ℝ)
    (hq : ∀ j i l, 0 ≤ q j i l)
    (hqsum : ∀ j, p j ≠ 0 → ∑ i, ∑ l, q j i l = 1)
    (hsupp : ∀ j i l, q j i l ≠ 0 → cell i = j) :
    tablePacketScore (mixTable p q) m (fun σ => w σ.1 σ.2) ℓ =
      (∑ j, Real.negMulLog (p j)) + ∑ j, p j * tablePacketScore (q j) m (w j) ℓ := by
  classical
  -- rows of `q j` outside class `j` vanish
  have hzero : ∀ j i l, cell i ≠ j → q j i l = 0 := by
    intro j i l h
    by_contra hne
    exact h (hsupp j i l hne)
  -- row sums of the mixture
  have hrow : ∀ i, (∑ σ, mixTable p q i σ) = p (cell i) * ∑ l, q (cell i) i l := by
    intro i
    unfold mixTable
    rw [Fintype.sum_sigma, Finset.sum_eq_single (cell i)]
    · rw [Finset.mul_sum]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro l _
      rw [hzero j i l (Ne.symm hj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- column sums of the mixture
  have hcol : ∀ σ : Σ j, k j, (∑ i, mixTable p q i σ) = p σ.1 * ∑ i, q σ.1 i σ.2 := by
    intro σ
    unfold mixTable
    rw [Finset.mul_sum]
  -- sums over the sigma type
  have hsig : ∀ F : ι → I → ℝ, (∑ i, ∑ j, F j i) = ∑ j, ∑ i, F j i := fun F =>
    Finset.sum_comm
  unfold tablePacketScore
  -- (1) the row entropy
  have h1 : (∑ i, Real.negMulLog (∑ σ, mixTable p q i σ)) =
      (∑ j, Real.negMulLog (p j)) + ∑ j, p j * ∑ i, Real.negMulLog (∑ l, q j i l) := by
    simp_rw [hrow, negMulLog_mul']
    rw [Finset.sum_add_distrib]
    congr 1
    · -- `Σ_i ρ_i negMulLog p_{cell i} = Σ_j negMulLog p_j`
      rw [← Finset.sum_fiberwise Finset.univ cell
        (fun i => (∑ l, q (cell i) i l) * Real.negMulLog (p (cell i)))]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hpj : p j = 0
      · rw [hpj, Real.negMulLog_zero]
        apply Finset.sum_eq_zero
        intro i hi
        rw [(Finset.mem_filter.mp hi).2, hpj]
        simp
      · have hs : (∑ i ∈ Finset.univ.filter (fun i => cell i = j),
            (∑ l, q (cell i) i l) * Real.negMulLog (p (cell i))) =
            (∑ i, ∑ l, q j i l) * Real.negMulLog (p j) := by
          rw [Finset.sum_mul]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => cell i = j)]
          have hnot : (∑ i ∈ Finset.univ.filter (fun i => ¬ cell i = j),
              (∑ l, q j i l) * Real.negMulLog (p j)) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have := (Finset.mem_filter.mp hi).2
            simp [hzero j i _ this]
          rw [hnot, add_zero]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        rw [hs, hqsum j hpj, one_mul]
    · rw [← Finset.sum_fiberwise Finset.univ cell
        (fun i => p (cell i) * Real.negMulLog (∑ l, q (cell i) i l))]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => cell i = j)]
      have hnot : (∑ i ∈ Finset.univ.filter (fun i => ¬ cell i = j),
          p j * Real.negMulLog (∑ l, q j i l)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        simp [hzero j i _ this]
      rw [hnot, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
  -- (2) the conditional term
  have h2 : (∑ i, ∑ σ, mixTable p q i σ *
        Real.log ((∑ i', mixTable p q i' σ) / mixTable p q i σ)) =
      ∑ j, p j * ∑ i, ∑ l, q j i l * Real.log ((∑ i', q j i' l) / q j i l) := by
    simp_rw [hcol, Fintype.sum_sigma]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold mixTable
    by_cases hpj : p j = 0
    · simp [hpj]
    by_cases hqz : q j i l = 0
    · simp [hqz]
    rw [mul_div_mul_left _ _ hpj]
    ring
  -- (3) the mass term
  have h3 : (∑ i, ∑ σ, mixTable p q i σ * Real.log (m i)) =
      ∑ j, p j * ∑ i, ∑ l, q j i l * Real.log (m i) := by
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold mixTable
    ring
  -- (4) the weight term
  have h4 : (∑ i, ∑ σ, mixTable p q i σ * w σ.1 σ.2) =
      ∑ j, p j * ∑ i, ∑ l, q j i l * w j l := by
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold mixTable
    ring
  rw [h1, h2, h3, h4]
  have hj : ∀ j, p j * ((∑ i, Real.negMulLog (∑ l, q j i l)) +
      1 / 2 * (∑ i, ∑ l, q j i l * Real.log ((∑ i', q j i' l) / q j i l)) +
      3 / 2 * (∑ i, ∑ l, q j i l * Real.log (m i)) + ℓ / 2 * (∑ i, ∑ l, q j i l * w j l)) =
      p j * (∑ i, Real.negMulLog (∑ l, q j i l)) +
      1 / 2 * (p j * ∑ i, ∑ l, q j i l * Real.log ((∑ i', q j i' l) / q j i l)) +
      3 / 2 * (p j * ∑ i, ∑ l, q j i l * Real.log (m i)) +
      ℓ / 2 * (p j * ∑ i, ∑ l, q j i l * w j l) := by
    intro j; ring
  simp only [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Mixture

end Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut
