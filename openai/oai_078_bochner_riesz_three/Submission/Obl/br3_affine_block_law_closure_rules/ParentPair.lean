import Submission.Obl.br3_affine_block_law_closure_rules.ParentSelection
import Submission.Obl.br3_affine_block_law_closure_rules.ParameterLocal
import Submission.Obl.br3_affine_block_law_closure_rules.ParameterPairs

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

noncomputable def pairMass {P V : Type*} [Fintype V]
    (q : P → V → ℝ) (T : Finset P) : ℝ := ∑ a ∈ T, ∑ k, q a k

noncomputable def parentPair {P V : Type*} [Fintype V] [DecidableEq P]
    (q : P → V → ℝ) (T : Finset P) (a : P) (k : V) : ℝ :=
  if a ∈ T then q a k / pairMass q T else 0

theorem parentPair_nonneg {P V : Type*} [Fintype V] [DecidableEq P]
    (q : P → V → ℝ) (hq : ∀ a k, 0 ≤ q a k) (T : Finset P) (a : P) (k : V) :
    0 ≤ parentPair q T a k := by
  have hM : 0 ≤ pairMass q T := sum_nonneg (fun a _ => sum_nonneg (fun k _ => hq a k))
  unfold parentPair
  split_ifs
  · exact div_nonneg (hq a k) hM
  · exact le_rfl

theorem parentPair_total {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P]
    (q : P → V → ℝ) (T : Finset P) (hM : 0 < pairMass q T) :
    ∑ a, ∑ k, parentPair q T a k = 1 := by
  simp only [parentPair, sum_ite_irrel, sum_const_zero, ← sum_filter, ← sum_div]
  have heq : univ.filter (fun a => a ∈ T) = T := by ext a; simp
  rw [heq]
  exact div_self hM.ne'

theorem parentPair_support {P V : Type*} [Fintype V] [DecidableEq P]
    (q : P → V → ℝ) (hq : ∀ a k, 0 ≤ q a k) (T : Finset P)
    (a : P) (k : V) (h : 0 < parentPair q T a k) : a ∈ T ∧ 0 < q a k := by
  unfold parentPair at h
  split_ifs at h with ha
  · refine ⟨ha, ?_⟩
    by_contra hqa
    have hz := le_antisymm (not_lt.mp hqa) (hq a k)
    rw [hz, zero_div] at h
    exact lt_irrefl _ h
  · exact False.elim (lt_irrefl _ h)

theorem parentPair_event {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P]
    (q : P → V → ℝ) (T : Finset P) (E : Finset V) :
    ∑ a, ∑ k ∈ E, parentPair q T a k = (∑ a ∈ T, ∑ k ∈ E, q a k) / pairMass q T := by
  simp only [parentPair, sum_ite_irrel, sum_const_zero, ← sum_filter, ← sum_div]
  have heq : univ.filter (fun a => a ∈ T) = T := by ext a; simp
  rw [heq]

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

theorem exists_pair_parent (q : Fin D.M → Fin D.M → ℝ)
    (hq : ∀ a k, 0 ≤ q a k) (hq1 : ∑ a, ∑ k, q a k = 1)
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k) (b : ℕ) :
    ∃ k : Fin D.M, 0 < D.parameterMass b k ∧
      0 < pairMass q (D.parameterParent b k) ∧
      D.parameterMass b k ≤ pairMass q (D.parameterParent b k) := by
  classical
  have hrow (a : Fin D.M) : ∑ k, q a k ≤ C * D.ν a := by
    calc
      _ ≤ ∑ k, C * D.parameterPair a k := sum_le_sum (fun k _ => hdom a k)
      _ = _ := by rw [← mul_sum, D.parameterPair_first]
  obtain ⟨k, hQ, hret⟩ := exists_reference_heavy_parent D.ν (fun a => ∑ k, q a k)
    D.label_nonneg (fun a => sum_nonneg (fun k _ => hq a k)) D.label_total hq1
    (D.parameterPrefix b)
  change 0 < pairMass q (D.parameterParent b k) at hQ
  change D.parameterMass b k ≤ pairMass q (D.parameterParent b k) at hret
  have hupper : pairMass q (D.parameterParent b k) ≤ C * D.parameterMass b k := by
    calc
      _ ≤ ∑ a ∈ D.parameterParent b k, C * D.ν a := sum_le_sum (fun a _ => hrow a)
      _ = _ := by rw [← mul_sum]; rfl
  have hM : 0 < D.parameterMass b k := pos_of_mul_pos_right (hQ.trans_le hupper) hC
  exact ⟨k, hM, hQ, hret⟩

theorem parentPair_product (hρ : 0 < ρ) (q : Fin D.M → Fin D.M → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k)
    (b : ℕ) (k₀ : Fin D.M) (hM : 0 < D.parameterMass b k₀)
    (hret : D.parameterMass b k₀ ≤ pairMass q (D.parameterParent b k₀))
    (a k : Fin D.M) :
    parentPair q (D.parameterParent b k₀) a k ≤
      (C * ρ ^ (-κ)) * D.localLaw b k₀ a * D.ν k := by
  classical
  by_cases ha : a ∈ D.parameterParent b k₀
  · rw [parentPair, ite_eq_left ha, localLaw, ite_eq_left ha]
    apply parent_product_le q D.ν D.ν D.label_nonneg D.label_nonneg
      (mul_nonneg hC (Real.rpow_nonneg hρ.le _)) hM hret
    intro a k
    calc
      _ ≤ C * D.parameterPair a k := hdom a k
      _ ≤ C * (ρ ^ (-κ) * D.ν a * D.ν k) :=
        mul_le_mul_of_nonneg_left (D.parameterPair_product hρ a k) hC
      _ = _ := by ring
  · rw [parentPair, ite_eq_right ha, localLaw, ite_eq_right ha, mul_zero, zero_mul]

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
