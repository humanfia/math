import ChallengeDeps
import Submission.Helpers
open Imo2021P6

namespace Submission

theorem imo2021_p6 (m : ℕ) (hm : 2 ≤ m) (A : Finset ℤ)
    (B : Fin m → Finset ℤ) (hB : ∀ k, B k ⊆ A)
    (hs : ∀ k, ∑ b ∈ B k, b = (m : ℤ) ^ (k.val + 1))
    : m ≤ 2 * A.card := by
  by_contra hcon
  push_neg at hcon
  -- hcon : 2 * A.card < m
  -- The map sending c : Fin m → Fin m to (a ↦ ∑ k, c k * [a ∈ B k]) into a small type.
  let g : (Fin m → Fin m) → (A → Fin (m * m)) := fun c a =>
    ⟨∑ k : Fin m, (c k).val * (if (a : ℤ) ∈ B k then 1 else 0), by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          (c k).val * (if (a : ℤ) ∈ B k then 1 else 0) ≤ m - 1 := by
        intro k _
        have hc : (c k).val ≤ m - 1 := by
          have := (c k).isLt
          omega
        split_ifs with hk
        · simpa using hc
        · simp
      calc ∑ k : Fin m, (c k).val * (if (a : ℤ) ∈ B k then 1 else 0)
          ≤ ∑ _k : Fin m, (m - 1) := Finset.sum_le_sum hterm
        _ = m * (m - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp
        _ < m * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      ⟩
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have hle := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fun, Fintype.card_fun] at hle
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    have hpow : (m * m) ^ A.card = m ^ (2 * A.card) := by
      rw [mul_pow, ← pow_add]
      congr 1
      omega
    rw [hpow] at hle
    have hlt : m ^ (2 * A.card) < m ^ m := Nat.pow_lt_pow_right (by omega) hcon
    omega
  obtain ⟨c, c', hgc, hne⟩ := Function.not_injective_iff.mp hnotinj
  -- the difference vector
  let d : Fin m → ℤ := fun k => ((c k).val : ℤ) - ((c' k).val : ℤ)
  -- For each a ∈ A, the incidence sums agree.
  have hval : ∀ a : A,
      ∑ k : Fin m, d k * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0) = 0 := by
    intro a
    have h1 : (g c a).val = (g c' a).val := by rw [hgc]
    change (∑ k : Fin m, (c k).val * (if (a : ℤ) ∈ B k then 1 else 0))
        = (∑ k : Fin m, (c' k).val * (if (a : ℤ) ∈ B k then 1 else 0)) at h1
    have h2 : ((∑ k : Fin m, (c k).val * (if (a : ℤ) ∈ B k then 1 else 0) : ℕ) : ℤ)
        = ((∑ k : Fin m, (c' k).val * (if (a : ℤ) ∈ B k then 1 else 0) : ℕ) : ℤ) := by
      rw [h1]
    have hL : ((∑ k : Fin m, (c k).val * (if (a : ℤ) ∈ B k then 1 else 0) : ℕ) : ℤ)
        = ∑ k : Fin m, ((c k).val : ℤ) * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_mul]
      congr 1
      split_ifs <;> norm_num
    have hR : ((∑ k : Fin m, (c' k).val * (if (a : ℤ) ∈ B k then 1 else 0) : ℕ) : ℤ)
        = ∑ k : Fin m, ((c' k).val : ℤ) * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_mul]
      congr 1
      split_ifs <;> norm_num
    have h2' : (∑ k : Fin m, ((c k).val : ℤ) * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0))
        = ∑ k : Fin m, ((c' k).val : ℤ) * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0) := by
      rw [← hL, h2, hR]
    have h3 : ∑ k : Fin m, d k * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0)
        = (∑ k : Fin m, ((c k).val : ℤ) * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0))
          - (∑ k : Fin m, ((c' k).val : ℤ) * (if (a : ℤ) ∈ B k then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [d, sub_mul]
    rw [h3, h2', sub_self]
  -- Weight by a and sum over A.
  have hsum0 : ∑ a ∈ A,
      (a : ℤ) * (∑ k : Fin m, d k * (if a ∈ B k then (1 : ℤ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [hval ⟨a, ha⟩, mul_zero]
  have hsum1 : ∑ a ∈ A,
        (a : ℤ) * (∑ k : Fin m, d k * (if a ∈ B k then (1 : ℤ) else 0))
      = ∑ k : Fin m, d k * ∑ a ∈ A, (a : ℤ) * (if a ∈ B k then (1 : ℤ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hinner : ∀ k : Fin m,
      ∑ a ∈ A, (a : ℤ) * (if a ∈ B k then (1 : ℤ) else 0) = (m : ℤ) ^ (k.val + 1) := by
    intro k
    have hfilter : A.filter (fun a => a ∈ B k) = B k := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hB k)]
    calc ∑ a ∈ A, (a : ℤ) * (if a ∈ B k then (1 : ℤ) else 0)
        = ∑ a ∈ A.filter (fun a => a ∈ B k), (a : ℤ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a _
          split_ifs <;> simp
      _ = ∑ a ∈ B k, (a : ℤ) := by rw [hfilter]
      _ = (m : ℤ) ^ (k.val + 1) := hs k
  have hmain : ∑ k : Fin m, d k * (m : ℤ) ^ (k.val + 1) = 0 := by
    rw [hsum1] at hsum0
    have hrew : (∑ k : Fin m, d k * ∑ a ∈ A, (a : ℤ) * (if a ∈ B k then (1 : ℤ) else 0))
        = ∑ k : Fin m, d k * (m : ℤ) ^ (k.val + 1) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hinner k]
    rw [hrew] at hsum0
    exact hsum0
  -- The difference vector is nonzero.
  have hdne : ∃ k : Fin m, d k ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    funext k
    apply Fin.ext
    have hk : ((c k).val : ℤ) = ((c' k).val : ℤ) := by
      have h0 : d k = 0 := h k
      simp only [d] at h0
      linarith
    exact_mod_cast hk
  -- Pick the nonzero coefficient with the smallest exponent.
  let S : Finset (Fin m) := Finset.univ.filter (fun k => d k ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hdne
    exact ⟨k, by simp [S, hk]⟩
  let k0 : Fin m := S.min' hS
  have hk0mem : k0 ∈ S := S.min'_mem hS
  have hk0d : d k0 ≠ 0 := by
    have := hk0mem
    simpa [S] using this
  have hk0min : ∀ k ∈ S, k0 ≤ k := fun k hk => S.min'_le k hk
  -- Restrict the sum to S.
  have hSsum : ∑ k ∈ S, d k * (m : ℤ) ^ (k.val + 1) = 0 := by
    have hcongr : ∑ k : Fin m, d k * (m : ℤ) ^ (k.val + 1)
        = ∑ k : Fin m, if d k ≠ 0 then d k * (m : ℤ) ^ (k.val + 1) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · rfl
      · have hk' : d k = 0 := by simpa using hk
        rw [hk', zero_mul]
    rw [hcongr, ← Finset.sum_filter] at hmain
    simpa [S] using hmain
  -- Factor out the smallest power m^(k0.val+1).
  have hfac : ∑ k ∈ S, d k * (m : ℤ) ^ (k.val + 1)
      = (m : ℤ) ^ (k0.val + 1) * ∑ k ∈ S, d k * (m : ℤ) ^ (k.val - k0.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0le : k0.val ≤ k.val := hk0min k hk
    have hexp : k.val + 1 = (k0.val + 1) + (k.val - k0.val) := by omega
    rw [hexp, pow_add]
    ring
  have hT : ∑ k ∈ S, d k * (m : ℤ) ^ (k.val - k0.val) = 0 := by
    have hMne : (m : ℤ) ^ (k0.val + 1) ≠ 0 := by
      have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      exact pow_ne_zero _ hm0
    have h := hSsum
    rw [hfac] at h
    exact (mul_eq_zero.mp h).resolve_left hMne
  -- m divides d k0.
  have hdvd : (m : ℤ) ∣ d k0 := by
    have hsplit : ∑ k ∈ S, d k * (m : ℤ) ^ (k.val - k0.val)
        = d k0 + ∑ k ∈ S.erase k0, d k * (m : ℤ) ^ (k.val - k0.val) := by
      conv_lhs => rw [← Finset.insert_erase hk0mem]
      rw [Finset.sum_insert (Finset.notMem_erase k0 S)]
      simp
    rw [hsplit] at hT
    have hdvd_sum : (m : ℤ) ∣ ∑ k ∈ S.erase k0, d k * (m : ℤ) ^ (k.val - k0.val) := by
      apply Finset.dvd_sum
      intro k hk
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      have hne' : k ≠ k0 := Finset.ne_of_mem_erase hk
      have hlt : k0.val < k.val := by
        have hle : k0.val ≤ k.val := hk0min k hkS
        have hne'' : k.val ≠ k0.val := fun h => hne' (Fin.ext h)
        omega
      obtain ⟨e, he⟩ : ∃ e, k.val - k0.val = e + 1 := ⟨k.val - k0.val - 1, by omega⟩
      rw [he, pow_succ]
      exact ⟨d k * (m : ℤ) ^ e, by ring⟩
    have hneg : d k0 = - ∑ k ∈ S.erase k0, d k * (m : ℤ) ^ (k.val - k0.val) := by
      linarith
    rw [hneg]
    exact dvd_neg.mpr hdvd_sum
  -- But |d k0| < m, so d k0 = 0.
  have habs : |d k0| < (m : ℤ) := by
    have h1 : ((c k0).val : ℤ) < (m : ℤ) := by exact_mod_cast (c k0).isLt
    have h2 : ((c' k0).val : ℤ) < (m : ℤ) := by exact_mod_cast (c' k0).isLt
    have h3 : (0 : ℤ) ≤ ((c k0).val : ℤ) := by positivity
    have h4 : (0 : ℤ) ≤ ((c' k0).val : ℤ) := by positivity
    rw [abs_lt]
    constructor <;> simp only [d] <;> omega
  have hzero : d k0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  exact hk0d hzero

end Submission
