import Submission.Obl.br3_affine_block_law_closure_rules.BlockSequences
import Submission.Obl.br3_affine_block_law_closure_rules.DirectionSelection
import Submission.Lib.BR3PacketCut.ConditionalCopies

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Lib.BR3PacketCut

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

/-- The actual two-label marginal obtained by replicating over a point. -/
noncomputable def parameterPair (k l : Fin D.M) : ℝ :=
  ∑ a, conditionalCopyLaw D.π ((a, k), l)

theorem parameterPair_nonneg (k l : Fin D.M) : 0 ≤ D.parameterPair k l :=
  sum_nonneg (fun a _ => conditionalCopyLaw_nonneg D.π D.nonneg ((a, k), l))

theorem parameterPair_symm (k l : Fin D.M) : D.parameterPair k l = D.parameterPair l k := by
  unfold parameterPair
  apply sum_congr rfl
  intro a _
  rw [conditionalCopyLaw_eq, conditionalCopyLaw_eq]
  ring

theorem parameterPair_first (k : Fin D.M) : ∑ l, D.parameterPair k l = D.ν k := by
  unfold parameterPair
  rw [sum_comm]
  simp_rw [conditionalCopyLaw_row D.π D.nonneg]
  exact (D.marginal k).symm

theorem parameterPair_second (l : Fin D.M) : ∑ k, D.parameterPair k l = D.ν l := by
  calc
    _ = ∑ k, D.parameterPair l k := sum_congr rfl (fun k _ => D.parameterPair_symm k l)
    _ = _ := D.parameterPair_first l

theorem parameterPair_total : ∑ k, ∑ l, D.parameterPair k l = 1 := by
  simp_rw [D.parameterPair_first]
  exact D.label_total

/-- One pair-product loss suffices for the actual label-pair marginal. -/
theorem parameterPair_product (hρ : 0 < ρ) (k l : Fin D.M) :
    D.parameterPair k l ≤ ρ ^ (-κ) * D.ν k * D.ν l := by
  have hpt (a : Fin D.N) :
      conditionalCopyLaw D.π ((a, k), l) ≤ ρ ^ (-κ) * D.ν k * D.π a l := by
    rw [conditionalCopyLaw_eq]
    by_cases ha : (∑ j, D.π a j) = 0
    · rw [ha, div_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) (D.label_nonneg k)) (D.nonneg a l)
    · have ham : 0 < ∑ j, D.π a j :=
        lt_of_le_of_ne (sum_nonneg (fun j _ => D.nonneg a j)) (Ne.symm ha)
      apply (div_le_iff₀ ham).mpr
      calc
        _ ≤ (ρ ^ (-κ) * (∑ j, D.π a j) * D.ν k) * D.π a l :=
          mul_le_mul_of_nonneg_right (D.pair a k).2 (D.nonneg a l)
        _ = _ := by ring
  unfold parameterPair
  calc
    _ ≤ ∑ a, ρ ^ (-κ) * D.ν k * D.π a l := sum_le_sum (fun a _ => hpt a)
    _ = _ := by rw [← mul_sum, ← D.marginal l]

end GroupedBlockLaw

namespace BlockLawSequence

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ)

abbrev PairSpace (j : ℕ) := Fin (S.law j).M × Fin (S.law j).M

noncomputable def pairLaw (j : ℕ) (ω : S.PairSpace j) : ℝ :=
  (S.law j).parameterPair ω.1 ω.2

noncomputable def pairDirection (j : ℕ) (ω : S.PairSpace j) : ProjectiveDirection :=
  projectiveDirection ((S.law j).g ω.2 - (S.law j).g ω.1)
    ((S.law j).e ω.2 - (S.law j).e ω.1)

def pairPin (j : ℕ) (i : Fin 2) (ω : S.PairSpace j) : Fin (S.law j).M :=
  if i = 0 then ω.1 else ω.2

/-- The two full-pin direction profiles are selected from actual replicas
of the original block laws, after the block sequence has been fixed. -/
theorem selectPairDirections :
    Nonempty (DirectionProfileSelection S.ρ S.pairLaw S.pairDirection S.pairPin) := by
  apply exists_directionProfileSelection S.ρ S.precision_pos S.precision_half S.precision_limit
    S.pairLaw
  · intro j ω
    exact (S.law j).parameterPair_nonneg ω.1 ω.2
  · intro j
    simpa only [Fintype.sum_prod_type, pairLaw] using (S.law j).parameterPair_total

end BlockLawSequence

end Submission.Obl.br3_affine_block_law_closure_rules
