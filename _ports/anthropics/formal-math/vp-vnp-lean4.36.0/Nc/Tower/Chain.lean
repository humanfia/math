/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Tower.Layer

/-!
# The chain of subgroups
-/

set_option linter.unusedSectionVars false

namespace Nc.Tower

variable {h n : ℕ} [NeZero h]

/-- The kernel of the value at s = 0. -/
noncomputable def Ker (h n : ℕ) [NeZero h] : Subgroup (G h n) := (evG : G h n →* SL2 h).ker

theorem mem_Ker {g : G h n} : g ∈ Ker h n ↔ evG g = 1 := Iff.rfl

/-- **Paper: Section sec:tower.** "Let K_n be the kernel of s ↦ 0; it is a 2-group of order 2^((h²−1)n)." -/
theorem _root_.Paper.prop_tower_kernel (h n : ℕ) [NeZero h] :
    IsPGroup 2 (Ker h n) ∧ Nat.card (Ker h n) = 2 ^ ((h ^ 2 - 1) * n) :=
  ⟨IsPGroup.of_card card_ker_evG, card_ker_evG⟩

/-- The exponent of the number b of chambers at a vertex: b = 2^e. -/
def ee (h : ℕ) : ℕ := h * (h - 1) / 2

/-- The number of steps of the tower. -/
def JJ (h n : ℕ) : ℕ := (h ^ 2 - 1) * n / ee h

theorem exists_chain (h n : ℕ) [NeZero h] : ∃ Γ : ℕ → Subgroup (G h n), Γ 0 = ⊥ ∧ (∀ j, Γ j ≤ Γ (j + 1)) ∧
    (∀ j, Γ j ≤ Ker h n) ∧ ∀ j ≤ JJ h n, Nat.card (Γ j) = (2 ^ ee h) ^ j := by
  classical
  -- The top subgroup of `Ker h n` has the same cardinality as `Ker h n` itself.
  have htop : Nat.card (⊤ : Subgroup (Ker h n)) = Nat.card (Ker h n) :=
    Nat.card_congr
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => rfl }
  -- There is a subgroup of `Ker h n` of order `2 ^ (ee h * JJ h n)`.
  have hbase : ∃ K : Subgroup (Ker h n), Nat.card K = 2 ^ (ee h * JJ h n) := by
    have hdvd : 2 ^ (ee h * JJ h n) ∣ Nat.card (⊤ : Subgroup (Ker h n)) := by
      rw [htop, (Paper.prop_tower_kernel h n).2]
      refine pow_dvd_pow 2 ?_
      exact Nat.mul_div_le _ _
    obtain ⟨K, hcard, _⟩ :=
      (Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two (⊤ : Subgroup (Ker h n)) hdvd :
        ∃ K : Subgroup (Ker h n), Nat.card K = 2 ^ (ee h * JJ h n) ∧ K ≤ ⊤)
    exact ⟨K, hcard⟩
  obtain ⟨A0, hA0⟩ := hbase
  -- One step downwards: from a subgroup of order `2 ^ (ee h * (JJ h n - k))` get one of order
  -- `2 ^ (ee h * (JJ h n - (k + 1)))` inside it.
  have step : ∀ k, ∀ K : Subgroup (Ker h n), Nat.card K = 2 ^ (ee h * (JJ h n - k)) →
      ∃ K' : Subgroup (Ker h n), Nat.card K' = 2 ^ (ee h * (JJ h n - (k + 1))) ∧ K' ≤ K := by
    intro k K hK
    refine Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two K ?_
    rw [hK]
    refine pow_dvd_pow 2 ?_
    exact Nat.mul_le_mul_left (ee h) (by omega)
  have step' : ∀ k, ∀ H : {H : Subgroup (Ker h n) // Nat.card H = 2 ^ (ee h * (JJ h n - k))},
      ∃ H' : {H' : Subgroup (Ker h n) // Nat.card H' = 2 ^ (ee h * (JJ h n - (k + 1)))},
        H'.1 ≤ H.1 := by
    intro k H
    obtain ⟨K', hcard, hle⟩ := step k H.1 H.2
    exact ⟨⟨K', hcard⟩, hle⟩
  choose nxt hnxt using step'
  let f : (k : ℕ) → {H : Subgroup (Ker h n) // Nat.card H = 2 ^ (ee h * (JJ h n - k))} :=
    fun k => Nat.rec ⟨A0, hA0⟩ nxt k
  have hf : ∀ k, (f (k + 1)).1 ≤ (f k).1 := fun k => hnxt k (f k)
  refine ⟨fun j => if j = 0 then (⊥ : Subgroup (Ker h n)).map (Ker h n).subtype
      else ((f (JJ h n - j)).1).map (Ker h n).subtype, ?_, ?_, ?_, ?_⟩
  · simp only [if_pos rfl]
    exact Subgroup.map_bot _
  · intro j
    by_cases hj : j = 0
    · have hj' : ¬ (j + 1 = 0) := by omega
      simp only [if_pos hj, if_neg hj']
      exact Subgroup.map_mono bot_le
    · have hj' : ¬ (j + 1 = 0) := by omega
      simp only [if_neg hj, if_neg hj']
      refine Subgroup.map_mono ?_
      by_cases hjc : j + 1 ≤ JJ h n
      · have hidx : JJ h n - j = JJ h n - (j + 1) + 1 := by omega
        calc (f (JJ h n - j)).1 = (f (JJ h n - (j + 1) + 1)).1 := by rw [hidx]
          _ ≤ (f (JJ h n - (j + 1))).1 := hf (JJ h n - (j + 1))
      · have hJ : JJ h n < j + 1 := by omega
        have h1 : JJ h n - j = 0 := by omega
        have h2 : JJ h n - (j + 1) = 0 := by omega
        rw [h1, h2]
  · intro j
    by_cases hj : j = 0
    · simp only [if_pos hj]
      intro g hg
      obtain ⟨k, _, rfl⟩ := hg
      exact k.2
    · simp only [if_neg hj]
      intro g hg
      obtain ⟨k, _, rfl⟩ := hg
      exact k.2
  · intro j hj
    by_cases hj0 : j = 0
    · simp only [if_pos hj0]
      rw [Nat.card_congr (((⊥ : Subgroup (Ker h n)).equivMapOfInjective _
          (Subgroup.subtype_injective _)).toEquiv.symm), hj0]
      simp
    · simp only [if_neg hj0]
      rw [Nat.card_congr (((f (JJ h n - j)).1).equivMapOfInjective _
          (Subgroup.subtype_injective _)).toEquiv.symm, (f (JJ h n - j)).2]
      have hidx : JJ h n - (JJ h n - j) = j := by omega
      rw [hidx, pow_mul]

end Nc.Tower
