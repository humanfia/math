import Submission.Obl.br3_affine_block_law_closure_rules.PairDirectionCaps
import Submission.Obl.br3_affine_block_law_closure_rules.ParentSelection

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3PacketCut Submission.Lib.BR3FiniteCore

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

noncomputable def frameLaw (k : Fin D.M) (a : Fin D.N) : ℝ := D.π a k / D.ν k

theorem frameLaw_nonneg (k : Fin D.M) (a : Fin D.N) : 0 ≤ D.frameLaw k a :=
  div_nonneg (D.nonneg a k) (D.label_nonneg k)

theorem frameLaw_total (k : Fin D.M) (hk : 0 < D.ν k) : ∑ a, D.frameLaw k a = 1 := by
  unfold frameLaw
  rw [← sum_div, ← D.marginal k, div_self hk.ne']

theorem copy_pair_bound (hρ : 0 < ρ) (a : Fin D.N) (k l : Fin D.M) :
    conditionalCopyLaw D.π ((a, k), l) ≤ ρ ^ (-κ) * D.π a k * D.ν l := by
  rw [conditionalCopyLaw_eq]
  by_cases ha : (∑ j, D.π a j) = 0
  · rw [ha, div_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) (D.nonneg a k)) (D.label_nonneg l)
  · have ha0 : 0 < ∑ j, D.π a j :=
      lt_of_le_of_ne (sum_nonneg (fun j _ => D.nonneg a j)) (Ne.symm ha)
    apply (div_le_iff₀ ha0).mpr
    have h := mul_le_mul_of_nonneg_left (D.pair a l).2 (D.nonneg a k)
    nlinarith only [h]

end GroupedBlockLaw

namespace PairDirectionData

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ ε : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} (P : PairDirectionData D ε)

noncomputable def pairWeight (k l : Fin D.M) : ℝ := P.law k l / D.parameterPair k l

theorem pairWeight_nonneg (k l : Fin D.M) : 0 ≤ P.pairWeight k l :=
  div_nonneg (P.nonneg k l) (D.parameterPair_nonneg k l)

theorem pairWeight_le (k l : Fin D.M) : P.pairWeight k l ≤ P.K := by
  by_cases h : D.parameterPair k l = 0
  · simp only [pairWeight, h, div_zero]
    exact P.K_pos.le
  · exact (div_le_iff₀ (lt_of_le_of_ne (D.parameterPair_nonneg k l) (Ne.symm h))).mpr (P.domination k l)

/-- Lift the selected full-pair density to the unchanged physical
conditional replicas. The exact selected pair marginal is preserved. -/
noncomputable def physicalPair (a : Fin D.N) (k l : Fin D.M) : ℝ :=
  conditionalCopyLaw D.π ((a, k), l) * P.pairWeight k l

theorem physicalPair_nonneg (a : Fin D.N) (k l : Fin D.M) : 0 ≤ P.physicalPair a k l :=
  mul_nonneg (conditionalCopyLaw_nonneg D.π D.nonneg _) (P.pairWeight_nonneg k l)

theorem physicalPair_marginal (k l : Fin D.M) : ∑ a, P.physicalPair a k l = P.law k l := by
  unfold physicalPair
  rw [← sum_mul]
  change D.parameterPair k l * (P.law k l / D.parameterPair k l) = P.law k l
  by_cases h : D.parameterPair k l = 0
  · have hz : P.law k l = 0 := by
      have hp := P.domination k l
      rw [h, mul_zero] at hp
      exact le_antisymm hp (P.nonneg k l)
    rw [h, hz, zero_mul]
  · exact mul_div_cancel₀ _ h

theorem physicalPair_total : ∑ a, ∑ k, ∑ l, P.physicalPair a k l = 1 := by
  rw [sum_comm]
  conv_lhs => arg 2; ext k; rw [sum_comm]
  simp_rw [P.physicalPair_marginal]
  exact P.total

theorem physicalPair_domination (a : Fin D.N) (k l : Fin D.M) :
    P.physicalPair a k l ≤ P.K * conditionalCopyLaw D.π ((a, k), l) := by
  have h := mul_le_mul_of_nonneg_left (P.pairWeight_le k l) (conditionalCopyLaw_nonneg D.π D.nonneg ((a,k),l))
  simpa only [physicalPair, mul_comm] using h

theorem physicalPair_product (hρ : 0 < ρ) (a : Fin D.N) (k l : Fin D.M) :
    P.physicalPair a k l ≤ (P.K * ρ ^ (-κ)) * D.π a k * D.ν l := by
  apply (P.physicalPair_domination a k l).trans
  have h := mul_le_mul_of_nonneg_left (D.copy_pair_bound hρ a k l) P.K_pos.le
  simpa only [mul_assoc] using h

theorem physicalPair_support {a : Fin D.N} {k l : Fin D.M} (h : 0 < P.physicalPair a k l) :
    0 < D.π a k ∧ 0 < D.π a l ∧ 0 < P.law k l := by
  have hleft : 0 < D.π a k := by
    by_contra hn
    have hz := le_antisymm (not_lt.mp hn) (D.nonneg a k)
    simp only [physicalPair, conditionalCopyLaw_eq, hz, zero_mul, zero_div] at h
    exact lt_irrefl _ h
  have hright : 0 < D.π a l := by
    by_contra hn
    have hz := le_antisymm (not_lt.mp hn) (D.nonneg a l)
    simp only [physicalPair, conditionalCopyLaw_eq, hz, mul_zero, zero_div, zero_mul] at h
    exact lt_irrefl _ h
  refine ⟨hleft, hright, ?_⟩
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) (P.nonneg k l)
  simp only [physicalPair, pairWeight, hz, zero_div, mul_zero] at h
  exact lt_irrefl _ h

noncomputable def rowMass (k : Fin D.M) : ℝ := ∑ l, P.law k l

theorem rowMass_nonneg (k : Fin D.M) : 0 ≤ P.rowMass k := sum_nonneg (fun l _ => P.nonneg k l)

theorem rowMass_le (k : Fin D.M) : P.rowMass k ≤ P.K * D.ν k := by
  calc
    _ ≤ ∑ l, P.K * D.parameterPair k l := sum_le_sum (fun l _ => P.domination k l)
    _ = _ := by rw [← mul_sum, D.parameterPair_first]

theorem exists_heavy_pin : ∃ k, 0 < P.rowMass k ∧ 0 < D.ν k ∧ D.ν k ≤ P.rowMass k := by
  classical
  obtain ⟨k, hQ, hret⟩ := exists_reference_heavy_parent D.ν P.rowMass D.label_nonneg P.rowMass_nonneg
    D.label_total P.total id
  simp only [fiberIn, id_eq, filter_eq', mem_univ, if_pos, sum_singleton] at hQ hret
  have hk : 0 < D.ν k := pos_of_mul_pos_right (hQ.trans_le (P.rowMass_le k)) P.K_pos.le
  exact ⟨k, hQ, hk, hret⟩

noncomputable def pinGraph (k : Fin D.M) (a : Fin D.N) (l : Fin D.M) : ℝ :=
  P.physicalPair a k l / P.rowMass k

noncomputable def pinLaw (k l : Fin D.M) : ℝ := P.law k l / P.rowMass k

theorem pinGraph_nonneg (k : Fin D.M) (a : Fin D.N) (l : Fin D.M) : 0 ≤ P.pinGraph k a l :=
  div_nonneg (P.physicalPair_nonneg a k l) (P.rowMass_nonneg k)

theorem pinGraph_label (k l : Fin D.M) : ∑ a, P.pinGraph k a l = P.pinLaw k l := by
  unfold pinGraph pinLaw
  rw [← sum_div, P.physicalPair_marginal]

theorem pinGraph_total (k : Fin D.M) (hQ : 0 < P.rowMass k) : ∑ a, ∑ l, P.pinGraph k a l = 1 := by
  rw [sum_comm]
  simp_rw [P.pinGraph_label]
  unfold pinLaw
  rw [← sum_div]
  exact div_self hQ.ne'

theorem pinGraph_support {k : Fin D.M} {a : Fin D.N} {l : Fin D.M} (h : 0 < P.pinGraph k a l) :
    0 < D.π a k ∧ 0 < D.π a l ∧ 0 < P.law k l := by
  apply P.physicalPair_support
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) (P.physicalPair_nonneg a k l)
  simp only [pinGraph, hz, zero_div] at h
  exact lt_irrefl _ h

theorem pinGraph_product (hρ : 0 < ρ) (k : Fin D.M) (hk : 0 < D.ν k)
    (hret : D.ν k ≤ P.rowMass k) (a : Fin D.N) (l : Fin D.M) :
    P.pinGraph k a l ≤ (P.K * ρ ^ (-κ)) * D.frameLaw k a * D.ν l := by
  exact parent_product_le (P.physicalPair · k ·) (D.π · k) D.ν (fun a => D.nonneg a k)
    D.label_nonneg (mul_nonneg P.K_pos.le (Real.rpow_nonneg hρ.le _)) hk hret
    (fun a l => P.physicalPair_product hρ a k l) a l

theorem pinLaw_cap (hρ : 0 < ρ) (k : Fin D.M) (hQ : 0 < P.rowMass k)
    (hret : D.ν k ≤ P.rowMass k) (z R : ℝ) (hR : ρ ≤ R) (hR1 : R ≤ 1) :
    ∑ l ∈ univ.filter (fun l => |P.slope k l - z| ≤ R), P.pinLaw k l ≤ ρ ^ (-ε) * R ^ s := by
  unfold pinLaw
  rw [← sum_div]
  apply (div_le_iff₀ hQ).mpr
  exact (P.row_cap k z R hR hR1).trans
    (mul_le_mul_of_nonneg_left hret (mul_nonneg (Real.rpow_nonneg hρ.le _)
      (Real.rpow_nonneg (hρ.le.trans hR) _)))

end PairDirectionData

end Submission.Obl.br3_affine_block_law_closure_rules
