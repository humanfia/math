import Mathlib

/--
Let $S$ be the set of sequences of length $2018$ whose terms are in the set $\{1,2,3,4,5,6,10\}$ and sum to $3860$. Prove that the cardinality of $S$ is at most $2^{3860} \cdot \left(\frac{2018}{2048}\right)^{2018}$.
-/
theorem putnam_2018_b6
  (S : Finset (Fin 2018 → ℤ))
  (hS : S = {s : Fin 2018 → ℤ | (∀ i : Fin 2018, s i ∈ ({1, 2, 3, 4, 5, 6, 10} : Set ℤ)) ∧ (∑ i : Fin 2018, s i) = 3860}) :
  S.card ≤ 2 ^ 3860 * ((2018 : ℝ) / 2048) ^ 2018 :=
by
  classical
  let A : Finset ℤ := {1, 2, 3, 4, 5, 6, 10}
  let T : Finset (Fin 2018 → ℤ) := Fintype.piFinset fun _ : Fin 2018 => A
  let w : ℤ → ℝ := fun z => (1 / 2 : ℝ) ^ z.toNat
  let c : ℝ := (1 / 2 : ℝ) ^ 3860
  have hS_mem :
      ∀ {s : Fin 2018 → ℤ}, s ∈ S →
        (∀ i : Fin 2018, s i ∈ ({1, 2, 3, 4, 5, 6, 10} : Set ℤ)) ∧
          (∑ i : Fin 2018, s i) = 3860 := by
    intro s hs
    have hsset : s ∈ (S : Set (Fin 2018 → ℤ)) := by
      simpa using hs
    simpa [hS] using hsset
  have hS_val_mem_A : ∀ {s : Fin 2018 → ℤ}, s ∈ S → ∀ i : Fin 2018, s i ∈ A := by
    intro s hs i
    simpa [A] using (hS_mem hs).1 i
  have hA_nonneg : ∀ {z : ℤ}, z ∈ A → 0 ≤ z := by
    intro z hz
    simp [A] at hz
    omega
  have hS_sub_T : S ⊆ T := by
    intro s hs
    change s ∈ Fintype.piFinset (fun _ : Fin 2018 => A)
    rw [Fintype.mem_piFinset]
    exact hS_val_mem_A hs
  have hweight : ∀ s ∈ S, (∏ i : Fin 2018, w (s i)) = c := by
    intro s hs
    have hs' := hS_mem hs
    have hnonneg : ∀ i : Fin 2018, 0 ≤ s i := by
      intro i
      exact hA_nonneg (hS_val_mem_A hs i)
    have hnat_sum_cast : ((∑ i : Fin 2018, (s i).toNat : ℕ) : ℤ) = 3860 := by
      rw [Nat.cast_sum]
      calc
        (∑ i : Fin 2018, ((s i).toNat : ℤ)) = ∑ i : Fin 2018, s i := by
          exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hnonneg i)
        _ = 3860 := hs'.2
    have hnat_sum : (∑ i : Fin 2018, (s i).toNat) = 3860 := by
      exact_mod_cast hnat_sum_cast
    calc
      (∏ i : Fin 2018, w (s i)) = ∏ i : Fin 2018, (1 / 2 : ℝ) ^ (s i).toNat := by
        simp [w]
      _ = (1 / 2 : ℝ) ^ (∑ i : Fin 2018, (s i).toNat) := by
        simpa using
          (Finset.prod_pow_eq_pow_sum (s := Finset.univ)
            (f := fun i : Fin 2018 => (s i).toNat) (a := (1 / 2 : ℝ)))
      _ = c := by
        simp [c, hnat_sum]
  have hprod_nonneg : ∀ s : Fin 2018 → ℤ, 0 ≤ ∏ i : Fin 2018, w (s i) := by
    intro s
    exact Finset.prod_nonneg fun i _ => by
      dsimp [w]
      positivity
  have hsumS_eq :
      (∑ s ∈ S, ∏ i : Fin 2018, w (s i)) = (S.card : ℝ) * c := by
    calc
      (∑ s ∈ S, ∏ i : Fin 2018, w (s i)) = ∑ _s ∈ S, c := by
        exact Finset.sum_congr rfl fun s hs => hweight s hs
      _ = (S.card : ℝ) * c := by
        simp [mul_comm]
  have hweighted_le :
      (S.card : ℝ) * c ≤ ∑ s ∈ T, ∏ i : Fin 2018, w (s i) := by
    rw [← hsumS_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub_T fun s _ _ => hprod_nonneg s
  have htotal_eval :
      (∑ s ∈ T, ∏ i : Fin 2018, w (s i)) =
        ((2018 : ℝ) / 2048) ^ 2018 := by
    have hpi :
        (∑ s ∈ T, ∏ i : Fin 2018, w (s i)) =
          ∏ _i : Fin 2018, ∑ z ∈ A, w z := by
      simpa [T] using
        (Finset.sum_prod_piFinset (s := A)
          (g := fun (_i : Fin 2018) (z : ℤ) => w z))
    have hA : (∑ z ∈ A, w z) = (2018 : ℝ) / 2048 := by
      norm_num [A, w, Int.toNat]
    calc
      (∑ s ∈ T, ∏ i : Fin 2018, w (s i)) =
          ∏ _i : Fin 2018, ∑ z ∈ A, w z := hpi
      _ = ∏ _i : Fin 2018, ((2018 : ℝ) / 2048) := by
        simp [hA]
      _ = ((2018 : ℝ) / 2048) ^ 2018 := by
        rw [div_pow]
        simp
  have hmain : (S.card : ℝ) * c ≤ ((2018 : ℝ) / 2048) ^ 2018 :=
    hweighted_le.trans_eq htotal_eval
  have hcanc : c * (2 : ℝ) ^ 3860 = 1 := by
    dsimp [c]
    rw [← mul_pow]
    norm_num
  calc
    (S.card : ℝ) = (S.card : ℝ) * 1 := by rw [mul_one]
    _ = (S.card : ℝ) * (c * (2 : ℝ) ^ 3860) := by rw [hcanc]
    _ = (S.card : ℝ) * c * (2 : ℝ) ^ 3860 := by rw [mul_assoc]
    _ ≤ (((2018 : ℝ) / 2048) ^ 2018) * (2 : ℝ) ^ 3860 := by
      exact mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = 2 ^ 3860 * ((2018 : ℝ) / 2048) ^ 2018 := by rw [mul_comm]
