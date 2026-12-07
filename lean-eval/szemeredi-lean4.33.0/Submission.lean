import ChallengeDeps
import Submission.FinitarySzemeredi

open LeanEval.Combinatorics
open scoped BigOperators

namespace Submission

private noncomputable def prefixCount (A : Set ℕ) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter fun k => k ∈ A).card

private noncomputable def translatedBlock (A : Set ℕ) (N i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun j => i * N + j ∈ A

private lemma sum_indicator_eq_prefixCount (A : Set ℕ) (m : ℕ) :
    (∑ k ∈ Finset.range m, A.indicator (fun _ => (1 : ℝ)) k) =
      (prefixCount A m : ℝ) := by
  classical
  rw [show prefixCount A m = ((Finset.range m).filter fun k => k ∈ A).card by rfl]
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ A <;> simp [hk]

private lemma prefixCount_mono (A : Set ℕ) {l m : ℕ} (hlm : l ≤ m) :
    prefixCount A l ≤ prefixCount A m := by
  classical
  rw [show prefixCount A l = ((Finset.range l).filter fun k => k ∈ A).card by rfl]
  rw [show prefixCount A m = ((Finset.range m).filter fun k => k ∈ A).card by rfl]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 hlm, hk.2⟩

private lemma prefixCount_eq_sum_fin (A : Set ℕ) (m : ℕ) :
    prefixCount A m = ∑ k : Fin m, A.indicator (fun _ => (1 : ℕ)) k := by
  classical
  rw [show prefixCount A m = ((Finset.range m).filter fun k => k ∈ A).card by rfl]
  rw [Finset.card_filter]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ A <;> simp [hk]

private lemma translatedBlock_card_eq_sum_fin (A : Set ℕ) (N i : ℕ) :
    (translatedBlock A N i).card =
      ∑ j : Fin N, A.indicator (fun _ => (1 : ℕ)) (i * N + j) := by
  classical
  rw [show translatedBlock A N i =
    (Finset.range N).filter (fun j => i * N + j ∈ A) by rfl]
  rw [Finset.card_filter]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => A.indicator (fun _ => (1 : ℕ)) (i * N + j)) N]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : i * N + j ∈ A <;> simp [hj]

private lemma prefixCount_mul_eq_sum_blocks (A : Set ℕ) (r N : ℕ) :
    prefixCount A (r * N) =
      ∑ i ∈ Finset.range r, (translatedBlock A N i).card := by
  classical
  rw [prefixCount_eq_sum_fin]
  rw [← (finProdFinEquiv (m := r) (n := N)).sum_comp
    (fun k : Fin (r * N) => A.indicator (fun _ => (1 : ℕ)) k)]
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [translatedBlock_card_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  change j.val + N * i.val = i.val * N + j.val
  ac_rfl

private lemma translatedBlock_subset (A : Set ℕ) (N i : ℕ) :
    translatedBlock A N i ⊆ Finset.range N := by
  classical
  exact Finset.filter_subset _ _

theorem szemeredi (A : Set ℕ) (h : 0 < upperDensity A) :
    ContainsArbitraryAPs A := by
  classical
  rw [ContainsArbitraryAPs]
  intro k
  let density : ℕ → ℝ := fun n =>
    (prefixCount A (n + 1) : ℝ) / (n + 1)
  have hUpper : upperDensity A = Filter.limsup density Filter.atTop := by
    unfold upperDensity density
    congr 1
    funext n
    rw [sum_indicator_eq_prefixCount]
  have hDensityCobounded :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop density := by
    apply Filter.isCoboundedUnder_le_of_le Filter.atTop
    intro n
    dsimp [density]
    positivity
  have hFrequent :
      ∃ᶠ n in Filter.atTop, upperDensity A / 2 < density n := by
    apply Filter.frequently_lt_of_lt_limsup hDensityCobounded
    rw [← hUpper]
    linarith
  let d := max 1 (k - 1)
  have hd : 1 ≤ d := by
    exact le_max_left _ _
  let q := ⌈4 / upperDensity A⌉₊
  have hqPos : 0 < q := by
    rw [Nat.ceil_pos]
    exact div_pos (by norm_num) h
  have hq : 1 ≤ q := hqPos
  have hqDensity : (4 : ℝ) ≤ (q : ℝ) * upperDensity A := by
    apply (div_le_iff₀ h).mp
    simpa only [q] using Nat.le_ceil (4 / upperDensity A)
  obtain ⟨N, hN, hFinite⟩ :=
    Submission.Helpers.finitarySzemeredi q d hq hd
  have hLate : ∀ᶠ n in Filter.atTop, N ≤ n + 1 := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    omega
  obtain ⟨n, hnDense, hnLate⟩ := (hFrequent.and_eventually hLate).exists
  let L := n + 1
  let C := prefixCount A L
  have hLPos : 0 < L := by
    simp [L]
  have hNL : N ≤ L := by
    simpa only [L] using hnLate
  have hDense : upperDensity A / 2 < (C : ℝ) / L := by
    simpa only [density, L, C, Nat.cast_add, Nat.cast_one] using hnDense
  have hStrongReal : (2 : ℝ) * L < (q : ℝ) * C := by
    have hLReal : (0 : ℝ) < L := by exact_mod_cast hLPos
    have hqReal : (0 : ℝ) < q := by exact_mod_cast hqPos
    have hRatio : upperDensity A / 2 * L < C :=
      (lt_div_iff₀ hLReal).mp hDense
    have hRatioScaled := mul_lt_mul_of_pos_left hRatio hqReal
    have hDensityScaled :=
      mul_le_mul_of_nonneg_right hqDensity (show (0 : ℝ) ≤ L / 2 by positivity)
    nlinarith
  have hStrong : 2 * L < q * C := by
    exact_mod_cast hStrongReal
  let blockCount := L / N + 1
  let M := blockCount * N
  have hBlockCountPos : 0 < blockCount := by
    simp [blockCount]
  have hNPos : 0 < N := by omega
  have hLM : L ≤ M := by
    have hRound := Nat.lt_mul_div_succ L hNPos
    calc
      L ≤ N * (L / N + 1) := hRound.le
      _ = M := by simp only [M, blockCount, Nat.mul_comm]
  have hMLN : M ≤ L + N := by
    have hDiv := Nat.div_mul_le_self L N
    dsimp [M, blockCount]
    rw [Nat.add_mul]
    omega
  have hM2L : M ≤ 2 * L := by omega
  have hCMono : C ≤ prefixCount A M := by
    exact prefixCount_mono A hLM
  have hMDense : M < q * prefixCount A M := by
    calc
      M ≤ 2 * L := hM2L
      _ < q * C := hStrong
      _ ≤ q * prefixCount A M := Nat.mul_le_mul_left q hCMono
  have hDenseBlock :
      ∃ i ∈ Finset.range blockCount,
        N ≤ q * (translatedBlock A N i).card := by
    by_contra hNoBlock
    push Not at hNoBlock
    have hSum :
        (∑ i ∈ Finset.range blockCount,
            q * (translatedBlock A N i).card) <
          ∑ _i ∈ Finset.range blockCount, N := by
      apply Finset.sum_lt_sum
      · intro i hi
        exact (hNoBlock i hi).le
      · refine ⟨0, Finset.mem_range.mpr hBlockCountPos, ?_⟩
        exact hNoBlock 0 (Finset.mem_range.mpr hBlockCountPos)
    have hOpposite : q * prefixCount A M < M := by
      dsimp [M]
      rw [prefixCount_mul_eq_sum_blocks]
      rw [Finset.mul_sum]
      simpa using hSum
    omega
  obtain ⟨i, _, hiDense⟩ := hDenseBlock
  obtain ⟨a, b, hb, _, hProgression⟩ :=
    hFinite (translatedBlock A N i) (translatedBlock_subset A N i) hiDense
  refine ⟨i * N + a, b, hb, ?_⟩
  intro j hjk
  have hjd : j ≤ d := by
    dsimp [d]
    omega
  have hjBlock := hProgression j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjd⟩)
  have hjA : i * N + (a + j * b) ∈ A := by
    rw [show translatedBlock A N i =
      (Finset.range N).filter (fun x => i * N + x ∈ A) by rfl] at hjBlock
    exact (Finset.mem_filter.mp hjBlock).2
  simpa only [Nat.mul_comm b j, Nat.add_assoc] using hjA

end Submission
