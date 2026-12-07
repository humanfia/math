import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.imo23p3_gaps_bounded`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.imo23p3_gaps_bounded`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/imo23p3_gaps_bounded/`
belong to this obligation.
-/

theorem Submission.imo23p3_gaps_bounded : ∀ (k : ℕ) (_hk : 2 ≤ k) (a : ℕ+ → ℕ+) (P : Polynomial ℤ), P.Monic → P.degree = k → (∀ n, n ≤ k → 0 ≤ P.coeff n) → (∀ n : ℕ+, P.eval ((a n) : ℤ) = ∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩) → (∀ m : ℕ, a ⟨m + 1, Nat.succ_pos m⟩ < a ⟨m + 2, Nat.succ_pos (m + 1)⟩) → ∃ B : ℕ, ∀ (m i : ℕ), i ≤ k → (a ⟨m + i + 1, Nat.succ_pos _⟩).val ≤ (a ⟨m + 1, Nat.succ_pos m⟩).val + B := by
  intro k hk a P hmonic hdeg hcoeff hrel hstrict
  -- Write `P = X ^ k + ∑ j < k, c_j X ^ j` and evaluate.
  have hnatDeg : P.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hcoeff_k : P.coeff k = 1 := by
    rw [← hnatDeg]; exact hmonic.coeff_natDegree
  have hexp : P = Polynomial.X ^ k + ∑ j ∈ Finset.range k, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    have h := Polynomial.as_sum_range_C_mul_X_pow P
    rw [hnatDeg, Finset.sum_range_succ, hcoeff_k] at h
    simp only [map_one, one_mul] at h
    calc P = ∑ j ∈ Finset.range k, Polynomial.C (P.coeff j) * Polynomial.X ^ j + Polynomial.X ^ k := h
      _ = Polynomial.X ^ k + ∑ j ∈ Finset.range k, Polynomial.C (P.coeff j) * Polynomial.X ^ j := add_comm _ _
  have heval : ∀ x : ℤ, P.eval x = x ^ k + ∑ j ∈ Finset.range k, P.coeff j * x ^ j := by
    intro x
    conv_lhs => rw [hexp]
    simp [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X]
  -- `C` is the sum of the coefficients of `P` (a natural number).
  set C : ℕ := ∑ j ∈ Finset.range k, (P.coeff j).toNat with hC_def
  have hC : (C : ℤ) = ∑ j ∈ Finset.range k, P.coeff j := by
    rw [hC_def]
    push_cast
    exact Finset.sum_congr rfl fun j hj => Int.toNat_of_nonneg (hcoeff j (le_of_lt (Finset.mem_range.mp hj)))
  -- For `x ≥ 1`, `P(x) ≤ (x + C) ^ k`.
  have hupper : ∀ x : ℤ, 1 ≤ x → P.eval x ≤ (x + (C : ℤ)) ^ k := by
    intro x hx
    rw [heval x]
    have h1 : ∑ j ∈ Finset.range k, P.coeff j * x ^ j ≤ ∑ j ∈ Finset.range k, P.coeff j * x ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hxj : x ^ j ≤ x ^ (k - 1) := pow_le_pow_right₀ hx (by omega)
      exact mul_le_mul_of_nonneg_left hxj (hcoeff j (le_of_lt hjlt))
    have h2 : ∑ j ∈ Finset.range k, P.coeff j * x ^ (k - 1) = (∑ j ∈ Finset.range k, P.coeff j) * x ^ (k - 1) := by
      rw [Finset.sum_mul]
    have hstep1 : x ^ k + ∑ j ∈ Finset.range k, P.coeff j * x ^ j ≤ x ^ k + (C : ℤ) * x ^ (k - 1) := by
      rw [hC]
      linarith
    have hfin : x ^ k + (C : ℤ) * x ^ (k - 1) ≤ (x + (C : ℤ)) ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hx0 : (0:ℤ) ≤ x := by linarith
      have hCnonneg : (0:ℤ) ≤ (C:ℤ) := by exact_mod_cast Nat.zero_le C
      have hxC : (0:ℤ) ≤ x + (C:ℤ) := by linarith
      have hpow : x ^ (k - 1) ≤ (x + (C:ℤ)) ^ (k - 1) := pow_le_pow_left₀ hx0 (by linarith) (k-1)
      have hsplit : x ^ k = x ^ (k - 1) * x := by
        conv_lhs => rw [hk1]
        rw [pow_succ]
      have hsplit2 : (x + (C:ℤ)) ^ k = (x + (C:ℤ)) ^ (k - 1) * (x + (C:ℤ)) := by
        conv_lhs => rw [hk1]
        rw [pow_succ]
      calc x ^ k + (C:ℤ) * x ^ (k - 1) = x ^ (k - 1) * x + (C:ℤ) * x ^ (k - 1) := by rw [hsplit]
        _ = x ^ (k - 1) * (x + (C:ℤ)) := by ring
        _ ≤ (x + (C:ℤ)) ^ (k - 1) * (x + (C:ℤ)) := mul_le_mul_of_nonneg_right hpow hxC
        _ = (x + (C:ℤ)) ^ k := by rw [hsplit2]
    linarith
  -- The sequence is strictly increasing, hence monotone.
  have hstrictFun : StrictMono (fun n : ℕ => (a ⟨n + 1, Nat.succ_pos n⟩).val) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact hstrict n
  have hmono : Monotone (fun n : ℕ => (a ⟨n + 1, Nat.succ_pos n⟩).val) := hstrictFun.monotone
  -- Push the hypothesis `(R)` to an equation in `ℕ`.
  have hrel' : ∀ n : ℕ+, P.eval (((a n).val : ℕ) : ℤ) = ((∏ i ∈ Finset.range k, (a ⟨n + i + 1, Nat.succ_pos _⟩).val : ℕ) : ℤ) := by
    intro n
    have h := hrel n
    have hprodval : ((∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) = ∏ i ∈ Finset.range k, (a ⟨n + i + 1, Nat.succ_pos _⟩).val := by
      rw [← PNat.coe_coeMonoidHom, map_prod]
    rw [hprodval] at h
    exact h
  -- One-step inequality `a_{m+2} ≤ a_{m+1} + C`.
  have step : ∀ m : ℕ, (a ⟨m + 2, Nat.succ_pos (m + 1)⟩).val ≤ (a ⟨m + 1, Nat.succ_pos m⟩).val + C := by
    intro m
    have hrel_m := hrel' ⟨m + 1, Nat.succ_pos m⟩
    -- each factor is at least `a_{m+2}`, so the product is at least `a_{m+2} ^ k`
    have hlower : (((a ⟨m + 1 + 1, Nat.succ_pos (m + 1)⟩).val : ℕ) : ℤ) ^ k ≤ ((∏ i ∈ Finset.range k, (a ⟨m + 1 + i + 1, Nat.succ_pos _⟩).val : ℕ) : ℤ) := by
      have hnat : (a ⟨m + 1 + 1, Nat.succ_pos (m + 1)⟩).val ^ k ≤ ∏ i ∈ Finset.range k, (a ⟨m + 1 + i + 1, Nat.succ_pos _⟩).val := by
        have h : ∏ i ∈ Finset.range k, (a ⟨m + 1 + 1, Nat.succ_pos (m + 1)⟩).val ≤ ∏ i ∈ Finset.range k, (a ⟨m + 1 + i + 1, Nat.succ_pos _⟩).val := by
          apply Finset.prod_le_prod
          intro i hi
          exact hmono (by omega)
        simpa [Finset.prod_const, Finset.card_range] using h
      exact_mod_cast hnat
    have hupper_m : P.eval (((a ⟨m + 1, Nat.succ_pos m⟩).val : ℕ) : ℤ) ≤ ((((a ⟨m + 1, Nat.succ_pos m⟩).val + C : ℕ)) : ℤ) ^ k := by
      have hx1 : (1:ℤ) ≤ (((a ⟨m + 1, Nat.succ_pos m⟩).val : ℕ) : ℤ) := by
        have hp : 0 < (a ⟨m + 1, Nat.succ_pos m⟩).val := (a ⟨m + 1, Nat.succ_pos m⟩).pos
        exact_mod_cast hp
      exact hupper _ hx1
    have hmain : (((a ⟨m + 1 + 1, Nat.succ_pos (m + 1)⟩).val : ℕ) : ℤ) ^ k ≤ ((((a ⟨m + 1, Nat.succ_pos m⟩).val + C : ℕ)) : ℤ) ^ k := by
      rw [hrel_m] at hupper_m
      exact hlower.trans hupper_m
    have hnat : (a ⟨m + 1 + 1, Nat.succ_pos (m + 1)⟩).val ^ k ≤ ((a ⟨m + 1, Nat.succ_pos m⟩).val + C) ^ k := by
      exact_mod_cast hmain
    exact (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hnat
  -- Telescoping: `a_{m+i+1} ≤ a_{m+1} + i·C`.
  refine ⟨k * C, ?_⟩
  intro m i hi
  have hg : ∀ i : ℕ, (a ⟨m + i + 1, Nat.succ_pos _⟩).val ≤ (a ⟨m + 1, Nat.succ_pos m⟩).val + i * C := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc (a ⟨m + (i + 1) + 1, Nat.succ_pos _⟩).val
          ≤ (a ⟨m + i + 1, Nat.succ_pos _⟩).val + C := by
            simpa [Nat.add_assoc] using step (m + i)
        _ ≤ ((a ⟨m + 1, Nat.succ_pos m⟩).val + i * C) + C := Nat.add_le_add_right ih C
        _ = (a ⟨m + 1, Nat.succ_pos m⟩).val + (i + 1) * C := by ring
  have hik : i * C ≤ k * C := Nat.mul_le_mul_right C hi
  calc (a ⟨m + i + 1, Nat.succ_pos _⟩).val ≤ (a ⟨m + 1, Nat.succ_pos m⟩).val + i * C := hg i
    _ ≤ (a ⟨m + 1, Nat.succ_pos m⟩).val + k * C := Nat.add_le_add_left hik _
