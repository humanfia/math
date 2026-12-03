/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ColumnCompletion.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.LocalScores
import Submission.Obl.br3_isotropic_uniform_rate_gap.Star

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A probability table has a positive column even when its finite
alphabets include unused labels. -/
theorem exists_positive_column {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1) :
    ∃ j, 0 < ∑ i, p i j := by
  have hh : 0 < ∑ j, ∑ i, p i j := by rw [sum_comm, hp1]; norm_num
  obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg (fun j _ => sum_nonneg (fun i _ => hp i j))).mp hh
  exact ⟨j, hj⟩

noncomputable def completeColumn {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1) (j : Fin m) : Fin m :=
  if 0 < ∑ i, p i j then j else Classical.choose (exists_positive_column p hp hp1)

theorem completeColumn_positive {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1) (j : Fin m) :
    0 < ∑ i, p i (completeColumn p hp hp1 j) := by
  unfold completeColumn
  split_ifs with h
  · exact h
  · exact Classical.choose_spec (exists_positive_column p hp hp1)

theorem completeColumn_eq_of_positive {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1)
    (i : Fin n) (j : Fin m) (hij : 0 < p i j) : completeColumn p hp hp1 j = j := by
  have hj : 0 < ∑ i, p i j := hij.trans_le (single_le_sum (fun k _ => hp k j) (mem_univ i))
  exact ite_eq_left hj

/-- Completing zero columns does not alter any actual time observation. -/
theorem completeColumn_condEnt {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1) (c : Fin m → ℝ) :
    Obs.condEnt (Function.uncurry p) (fun ω => c (completeColumn p hp hp1 ω.2)) Prod.fst =
      Obs.condEnt (Function.uncurry p) (fun ω => c ω.2) Prod.fst := by
  unfold Obs.condEnt
  congr 1
  apply Obs.ent_congr_support
  intro ω hω
  have hpos : 0 < p ω.1 ω.2 := lt_of_le_of_ne (hp ω.1 ω.2) (Ne.symm hω)
  exact Prod.ext (congrArg c (completeColumn_eq_of_positive p hp hp1 ω.1 ω.2 hpos)) rfl

/-- Fixed-shape transport scores are unchanged, including repeated-time
fibers. Geometry and time may therefore be copied on zero columns. -/
theorem completeColumn_score {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1)
    (γ ρ b a : ℝ) (c : Fin m → ℝ) :
    apertureTableScore γ ρ (fun _ => b) (fun _ => a)
      (fun j => c (completeColumn p hp hp1 j)) p =
    apertureTableScore γ ρ (fun _ => b) (fun _ => a) c p := by
  rw [apertureTableScore_constant γ ρ b a _ p hp hp1,
    apertureTableScore_constant γ ρ b a c p hp hp1, completeColumn_condEnt p hp hp1 c]

theorem constant_transportScore_eq_apertureTableScore {n m : ℕ}
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (c : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (γ ρ b a : ℝ) :
    transportScore ρ (fun _ => apertureWeight γ b a) p μ c =
      apertureTableScore γ ρ (fun _ => b) (fun _ => a) c p := by
  have hw : (∑ j, (∑ i, p i j) * apertureWeight γ b a) = apertureWeight γ b a := by
    rw [← sum_mul, sum_comm, hp1, one_mul]
  unfold transportScore apertureTableScore logTransport
  rw [tableInformation_eq_sum p hp, hw]
  simp_rw [hrow]
  unfold fiberMass
  simp only [mul_add, mul_left_comm, sum_add_distrib, ← mul_sum, ← sum_mul, hp1, one_mul, add_div]
  ring_nf
  simp only [← sum_mul]
  ring

end Submission.Obl.br3_selected_profile_affine_block_laws
