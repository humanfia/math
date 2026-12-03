import Submission.Obl.br3_affine_block_law_closure_rules.FiniteLaw

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter
open scoped Topology

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

/-- Increasing the loss keeps exactly the same finite data and probability
law. Only the inequalities are weakened. -/
noncomputable def weakenLoss (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ' : ℝ} (hκ : κ ≤ κ') :
    GroupedBlockLaw r A s σ ρ κ' := by
  have hloss : ρ ^ (-κ) ≤ ρ ^ (-κ') :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  refine {
    N := D.N, M := D.M, π := D.π, y := D.y, g := D.g, e := D.e, ν := D.ν, o := D.o
    pair := ?_, total := D.total, marginal := D.marginal, data_bound := D.data_bound
    parameter_bound := D.parameter_bound, shear := D.shear
    coordinate := ?_, parameter_caps := ?_, joint_child := ?_ }
  · intro a k
    refine ⟨D.nonneg a k, (D.pair a k).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hloss (sum_nonneg (fun l _ => D.nonneg a l))) (D.label_nonneg k)
  · intro k hk
    constructor
    · intro t
      exact ((D.coordinate k hk).1 t).trans (mul_le_mul_of_nonneg_right hloss
        (prod_nonneg (fun i _ => sum_nonneg (fun a _ => D.nonneg a k))))
    · intro i ℓ hℓ
      have h := (D.coordinate k hk).2 i ℓ hℓ
      constructor
      · intro t
        exact (h.1 t).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (hρ.le.trans hℓ) _)) hk.le)
      · intro hℓ1
        exact (h.2 hℓ1).trans (mul_le_mul_of_nonneg_right hloss
          (Real.rpow_nonneg (hρ.le.trans hℓ) _))
  · intro t ℓ hℓ
    have h := D.parameter_caps t ℓ hℓ
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (hρ.le.trans hℓ) _)),
      h.2.trans (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (hρ.le.trans hℓ) _))⟩
  · intro ht k b c hbc hc
    exact (D.joint_child ht k b c hbc hc).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hloss (by positivity)) (sum_nonneg (fun l _ => D.label_nonneg l)))

end GroupedBlockLaw

/-- A fixed block sequence is chosen before either directional profile. -/
structure BlockLawSequence {n : ℕ} (r : Fin 4 → Fin n) (A : Fin n → ℝ) (s σ : ℝ) where
  ρ : ℕ → ℝ
  κ : ℕ → ℝ
  precision_pos : ∀ j, 0 < ρ j
  precision_half : ∀ j, ρ j ≤ 1 / 2
  precision_limit : Tendsto ρ atTop (𝓝 0)
  loss_pos : ∀ j, 0 < κ j
  loss_limit : Tendsto κ atTop (𝓝 0)
  law : ∀ j, GroupedBlockLaw r A s σ (ρ j) (κ j)

theorem BlockLawFamily.sequence {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (H : BlockLawFamily r A s σ) : Nonempty (BlockLawSequence r A s σ) := by
  classical
  let κ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hκ (j : ℕ) : 0 < κ j := by dsimp [κ]; positivity
  have hex (j : ℕ) : ∃ ρ, 0 < ρ ∧ ρ < min (κ j) (1 / 2) ∧
      Nonempty (GroupedBlockLaw r A s σ ρ (κ j)) :=
    H (κ j) (hκ j) (min (κ j) (1 / 2)) (lt_min (hκ j) (by norm_num))
  choose ρ hρ hρlt hD using hex
  have hκlim : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨{
    ρ := ρ, κ := κ, precision_pos := hρ
    precision_half := fun j => (hρlt j).le.trans (min_le_right _ _)
    precision_limit := ?_, loss_pos := hκ, loss_limit := hκlim
    law := fun j => Classical.choice (hD j) }⟩
  exact squeeze_zero (fun j => (hρ j).le)
    (fun j => (hρlt j).le.trans (min_le_left _ _)) hκlim

def BlockLawSequence.reindex {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    BlockLawSequence r A s σ where
  ρ := S.ρ ∘ φ
  κ := S.κ ∘ φ
  precision_pos := fun j => S.precision_pos (φ j)
  precision_half := fun j => S.precision_half (φ j)
  precision_limit := S.precision_limit.comp hφ.tendsto_atTop
  loss_pos := fun j => S.loss_pos (φ j)
  loss_limit := S.loss_limit.comp hφ.tendsto_atTop
  law := fun j => S.law (φ j)

end Submission.Obl.br3_affine_block_law_closure_rules
