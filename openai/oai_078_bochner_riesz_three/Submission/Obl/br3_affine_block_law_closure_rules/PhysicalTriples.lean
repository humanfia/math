import Submission.Obl.br3_affine_block_law_closure_rules.PhysicalPairs

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3PacketCut

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

noncomputable def pointLaw (a : Fin D.N) : ℝ := ∑ k, D.π a k

theorem pointLaw_nonneg (a : Fin D.N) : 0 ≤ D.pointLaw a := sum_nonneg (fun k _ => D.nonneg a k)

theorem pointLaw_pos {a : Fin D.N} {k : Fin D.M} (ha : 0 < D.π a k) : 0 < D.pointLaw a :=
  ha.trans_le (single_le_sum (fun j _ => D.nonneg a j) (mem_univ k))

noncomputable def conditionalLabel (a : Fin D.N) (k : Fin D.M) : ℝ := D.π a k / D.pointLaw a

theorem conditionalLabel_nonneg (a : Fin D.N) (k : Fin D.M) : 0 ≤ D.conditionalLabel a k :=
  div_nonneg (D.nonneg a k) (D.pointLaw_nonneg a)

theorem conditionalLabel_total (a : Fin D.N) (ha : 0 < D.pointLaw a) : ∑ k, D.conditionalLabel a k = 1 := by
  unfold conditionalLabel
  rw [← sum_div, show (∑ k, D.π a k) = D.pointLaw a from rfl, div_self ha.ne']

theorem conditionalLabel_le (hρ : 0 < ρ) (a : Fin D.N) (k : Fin D.M) :
    D.conditionalLabel a k ≤ ρ ^ (-κ) * D.ν k := by
  by_cases hz : D.pointLaw a = 0
  · simp only [conditionalLabel, hz, div_zero]
    exact mul_nonneg (Real.rpow_nonneg hρ.le _) (D.label_nonneg k)
  · apply (div_le_iff₀ (lt_of_le_of_ne (D.pointLaw_nonneg a) (Ne.symm hz))).mpr
    convert (D.pair a k).2 using 1 <;> dsimp [pointLaw] <;> ring

end GroupedBlockLaw

namespace PairDirectionData

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ ε : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} (P : PairDirectionData D ε)

/-- The third label is sampled with the original conditional kernel;
the entire selected first-pair density remains attached to it. -/
noncomputable def physicalTriple (a : Fin D.N) (b : Fin D.M × Fin D.M) (l : Fin D.M) : ℝ :=
  P.physicalPair a b.1 b.2 * D.conditionalLabel a l

theorem physicalTriple_nonneg (a : Fin D.N) (b : Fin D.M × Fin D.M) (l : Fin D.M) :
    0 ≤ P.physicalTriple a b l :=
  mul_nonneg (P.physicalPair_nonneg a b.1 b.2) (D.conditionalLabel_nonneg a l)

theorem physicalTriple_pair (a : Fin D.N) (b : Fin D.M × Fin D.M) :
    ∑ l, P.physicalTriple a b l = P.physicalPair a b.1 b.2 := by
  unfold physicalTriple
  rw [← mul_sum]
  by_cases ha : 0 < P.physicalPair a b.1 b.2
  · rw [D.conditionalLabel_total a (D.pointLaw_pos (P.physicalPair_support ha).1), mul_one]
  · have hz := le_antisymm (not_lt.mp ha) (P.physicalPair_nonneg a b.1 b.2)
    rw [hz, zero_mul]

noncomputable def tripleLabels (l : Fin D.M) (b : Fin D.M × Fin D.M) : ℝ :=
  ∑ a, P.physicalTriple a b l

theorem tripleLabels_nonneg (l : Fin D.M) (b : Fin D.M × Fin D.M) : 0 ≤ P.tripleLabels l b :=
  sum_nonneg (fun a _ => P.physicalTriple_nonneg a b l)

theorem tripleLabels_pair (b : Fin D.M × Fin D.M) : ∑ l, P.tripleLabels l b = P.law b.1 b.2 := by
  unfold tripleLabels
  rw [sum_comm]
  simp_rw [P.physicalTriple_pair]
  exact P.physicalPair_marginal b.1 b.2

theorem tripleLabels_total : ∑ l, ∑ b, P.tripleLabels l b = 1 := by
  rw [sum_comm]
  simp_rw [P.tripleLabels_pair]
  simpa only [Fintype.sum_prod_type] using P.total

theorem physicalTriple_support {a : Fin D.N} {b : Fin D.M × Fin D.M} {l : Fin D.M}
    (h : 0 < P.physicalTriple a b l) :
    0 < D.π a b.1 ∧ 0 < D.π a b.2 ∧ 0 < D.π a l ∧ 0 < P.law b.1 b.2 := by
  have hp : 0 < P.physicalPair a b.1 b.2 :=
    pos_of_mul_pos_left h (D.conditionalLabel_nonneg a l)
  obtain ⟨h₀, h₁, hb⟩ := P.physicalPair_support hp
  have hl : 0 < D.π a l := by
    by_contra! hn
    have hz := le_antisymm hn (D.nonneg a l)
    simp only [physicalTriple, GroupedBlockLaw.conditionalLabel, hz, zero_div, mul_zero,
      lt_self_iff_false] at h
  exact ⟨h₀, h₁, hl, hb⟩

theorem tripleLabels_product (hρ : 0 < ρ) (l : Fin D.M) (b : Fin D.M × Fin D.M) :
    P.tripleLabels l b ≤ ρ ^ (-κ) * D.ν l * P.law b.1 b.2 := by
  calc
    _ ≤ ∑ a, P.physicalPair a b.1 b.2 * (ρ ^ (-κ) * D.ν l) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (D.conditionalLabel_le hρ a l)
        (P.physicalPair_nonneg a b.1 b.2))
    _ = _ := by rw [← sum_mul, P.physicalPair_marginal]; ring

theorem physicalTriple_product₀ (hρ : 0 < ρ) (a : Fin D.N) (b : Fin D.M × Fin D.M) (l : Fin D.M) :
    P.physicalTriple a b l ≤ (P.K * ρ ^ (-κ) * ρ ^ (-κ)) *
      D.π a b.1 * D.ν b.2 * D.ν l := by
  have h := mul_le_mul (P.physicalPair_product hρ a b.1 b.2) (D.conditionalLabel_le hρ a l)
    (D.conditionalLabel_nonneg a l)
    (mul_nonneg (mul_nonneg (mul_nonneg P.K_pos.le (Real.rpow_nonneg hρ.le _))
      (D.nonneg a b.1)) (D.label_nonneg b.2))
  change P.physicalPair a b.1 b.2 * D.conditionalLabel a l ≤ _
  nlinarith only [h]

theorem physicalTriple_product₁ (hρ : 0 < ρ) (a : Fin D.N) (b : Fin D.M × Fin D.M) (l : Fin D.M) :
    P.physicalTriple a b l ≤ (P.K * ρ ^ (-κ) * ρ ^ (-κ)) *
      D.π a b.2 * D.ν b.1 * D.ν l := by
  have hcopy : P.physicalPair a b.1 b.2 ≤ (P.K * ρ ^ (-κ)) * D.π a b.2 * D.ν b.1 := by
    apply (P.physicalPair_domination a b.1 b.2).trans
    have heq : conditionalCopyLaw D.π ((a, b.1), b.2) = conditionalCopyLaw D.π ((a, b.2), b.1) := by
      rw [conditionalCopyLaw_eq, conditionalCopyLaw_eq, mul_comm (D.π a b.1)]
    rw [heq]
    convert mul_le_mul_of_nonneg_left (D.copy_pair_bound hρ a b.2 b.1) P.K_pos.le using 1 <;> ring
  have h := mul_le_mul hcopy (D.conditionalLabel_le hρ a l) (D.conditionalLabel_nonneg a l)
    (mul_nonneg (mul_nonneg (mul_nonneg P.K_pos.le (Real.rpow_nonneg hρ.le _))
      (D.nonneg a b.2)) (D.label_nonneg b.1))
  change P.physicalPair a b.1 b.2 * D.conditionalLabel a l ≤ _
  nlinarith only [h]

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
