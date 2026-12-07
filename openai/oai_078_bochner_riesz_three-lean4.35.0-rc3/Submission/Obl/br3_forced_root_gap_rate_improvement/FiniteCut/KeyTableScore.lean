-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/KeyTableScore.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/KeyTableScore.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.RootClassTest
import Submission.Lib.BR3PacketFinite.Retained

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

section KeyTable

variable {n k : ℕ} (cls : Finset (Fin n)) (E : Fin n → CapKey n)
  (κ : Fin k → CapKey n)

theorem keyTable_nonneg (i : Fin n) (j : Fin k) : 0 ≤ keyTable cls E κ i j := by
  unfold keyTable
  split_ifs <;> positivity

theorem keyTable_column (j : Fin k) :
    (∑ i, keyTable cls E κ i j) = ((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card := by
  classical
  unfold keyTable
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hf : Finset.univ.filter (fun i => i ∈ cls ∧ E i = κ j) =
      cls.filter (fun i => E i = κ j) := by ext i; simp
  rw [hf]
  ring

variable {cls E κ}

theorem keyTable_probability (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty) :
    (∑ i, ∑ j, keyTable cls E κ i j) = 1 := by
  classical
  have hrow (i : Fin n) : (∑ j, keyTable cls E κ i j) =
      if i ∈ cls then 1 / (cls.card : ℝ) else 0 := by
    simpa only [mul_one] using keyTable_row hinj hcov i (fun _ => (1 : ℝ))
  simp_rw [hrow]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  exact mul_one_div_cancel hN.ne'

theorem sum_key_fiber_card (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty) :
    (∑ j, ((cls.filter (fun i => E i = κ j)).card : ℝ)) = cls.card := by
  have h := keyTable_probability hinj hcov hne
  rw [Finset.sum_comm] at h
  simp_rw [keyTable_column, ← Finset.sum_div] at h
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  exact (div_eq_one_iff_eq hN.ne').mp h

/-- Exact score of the actual uniform table assigned to its geometric
keys. This remains valid after an arbitrary restriction of the rows. -/
theorem keyTable_rootScoreNat (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty)
    (co : Fin n → ℂ) (γ ℓ : ℝ) (b a : Fin k → ℝ) :
    rootScoreNat (keyTable cls E κ) co γ ℓ b a =
      Real.log cls.card + (3 / 2 : ℝ) *
        (∑ i ∈ cls, (1 / (cls.card : ℝ)) * Real.log (‖co i‖ ^ 2)) +
      (1 / 2 : ℝ) * ∑ j,
        (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
          (Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ) +
            ℓ * apWeight γ (b j) (a j)) := by
  classical
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  have hrow (i : Fin n) : (∑ j, keyTable cls E κ i j) =
      if i ∈ cls then 1 / (cls.card : ℝ) else 0 := by
    simpa only [mul_one] using keyTable_row hinj hcov i (fun _ => (1 : ℝ))
  have hent : (∑ i, Real.negMulLog (∑ j, keyTable cls E κ i j)) = Real.log cls.card := by
    simp_rw [hrow]
    have he (i : Fin n) : Real.negMulLog (if i ∈ cls then 1 / (cls.card : ℝ) else 0) =
        if i ∈ cls then (1 / (cls.card : ℝ)) * Real.log cls.card else 0 := by
      split_ifs
      · exact negMulLog_inv_natCast hne.card_pos
      · simp
    simp_rw [he]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hm : (∑ i, ∑ j, keyTable cls E κ i j * Real.log (‖co i‖ ^ 2)) =
      ∑ i ∈ cls, (1 / (cls.card : ℝ)) * Real.log (‖co i‖ ^ 2) := by
    simp_rw [← Finset.sum_mul, hrow, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hc : (∑ i, ∑ j, keyTable cls E κ i j *
      Real.log ((∑ l, keyTable cls E κ l j) / keyTable cls E κ i j)) =
      ∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← keyTable_column cls E κ j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ cls ∧ E i = κ j
    · rw [keyTable_column, show keyTable cls E κ i j = 1 / (cls.card : ℝ) by
        simp only [keyTable, if_pos h]]
      congr 2
      field_simp
    · simp only [keyTable, if_neg h, zero_mul]
  have hw : (∑ i, ∑ j, keyTable cls E κ i j * apWeight γ (b j) (a j)) =
      ∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        apWeight γ (b j) (a j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, keyTable_column]
  unfold rootScoreNat
  rw [hent, hm, hc, hw]
  have hid : (∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
      (Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ) + ℓ * apWeight γ (b j) (a j))) =
      (∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ)) +
      ℓ * ∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        apWeight γ (b j) (a j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hid]
  ring

end KeyTable

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
