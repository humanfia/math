import Submission.Obl.k4_narrow_projected_row_parents.ModelLoss
import Submission.Obl.k4_narrow_projected_row_parents.SliceLayer
import Submission.Obl.k4_narrow_projected_row_parents.RowParents

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Set Filter
open Submission.Obl.k4_general_parent_projected_layers

noncomputable section

variable {α : Type} [MeasurableSpace α]

namespace Model

variable {cfg : Model α} {L a m s : ℝ} {τ : ℕ → ℕ} {H H' : ℕ → ℝ}
  {ρ' : ℕ → Measure (α × ℝ)} {β : ℕ → ℝ → ℝ} {n' : ℕ → ℝ → ℕ}
  {C : (k : ℕ) → (s : ℝ) → Fin (n' k s) → Set α}
  {tag : (k : ℕ) → (s : ℝ) → Fin (n' k s) → Fin 2 → ℤ}
  {u v : (k : ℕ) → (s : ℝ) → Fin (n' k s) → ℝ}
  {G : (k : ℕ) → (s : ℝ) → Fin (n' k s) → MvPolynomial (Fin 2) ℝ} {k : ℕ}

/-- A larger projected loss weakens the slice estimates, retaining its exact
assignments, palette, original reference sum and current coverage. -/
theorem Slice.mono_loss
    (h : Slice cfg false L a m τ H ρ' β n' C tag u v G k s)
    (hN : 0 < cfg.N (τ k)) (hH : 0 < H k) (hHH : H k ≤ H' k) :
    Slice cfg false L a m τ H' ρ' β n' C tag u v G k s := by
  have hl := h.good_layer.mono hN hH hHH (Real.rpow_nonneg hN.le _)
  obtain ⟨hβ, hlo, hup, hmeas, hdisj, hlabels⟩ := hl
  refine ⟨hβ, ?_, hup, hmeas, hdisj, hlabels,
    h.2.2.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal hHH), h.2.2.2.2.2.2.2⟩
  simpa only [Bool.false_eq_true, ite_false, neg_mul] using hlo

/-- The same narrow witness is available after increasing the model and
projected losses. The power-narrowness and actual source law are unchanged. -/
theorem NarrowWitness.withLoss
    (hw : NarrowWitness cfg L a m s τ H ρ' β n' C tag u v G)
    (hN : ∀ k, 0 < cfg.N (τ k)) (M : ℕ → ℝ)
    (hHH : ∀ k, H k ≤ H' k) (hM : ∀ k, M (τ k) ≤ H' k)
    (hHsub : Subpow (cfg.N ∘ τ) H') :
    NarrowWitness (cfg.withLoss M) L a m s τ H' ρ' β n' C tag u v G := by
  refine {
    mono := hw.mono
    loss := fun k => ⟨(hw.loss k).1.trans (hHH k), hM k⟩
    loss_subpower := hHsub
    retained := ?_
    slice := ?_
    narrow := hw.narrow }
  · intro k
    refine ⟨(hw.retained k).1, ?_⟩
    apply le_trans _ (hw.retained k).2
    exact ENNReal.ofReal_le_ofReal
      (inv_anti₀ (zero_lt_one.trans_le (hw.loss k).1) (hHH k))
  · intro k
    exact (hw.slice k).mono_loss (hN k) (zero_lt_one.trans_le (hw.loss k).1) (hHH k)

end Model

/-- The row-parent output uses the original measures and geometry, so it
returns from the enlarged-loss model with no change to its density floor. -/
theorem rowParents_withLoss_iff (cfg : Model α) (M : ℕ → ℝ) (r : ℝ) :
    RowParents (cfg.withLoss M) r ↔ RowParents cfg r := by
  constructor
  all_goals
    rintro ⟨e, he, C, hC, hsub, hfreq⟩
    refine ⟨e, he, C, hC, hsub, hfreq.mono ?_⟩
    rintro k ⟨RP⟩
    exact ⟨⟨RP.Q, RP.B, RP.lam, RP.G, RP.measurable_G, RP.G_sub, RP.mass,
      RP.B_le, RP.lam_le, RP.row⟩⟩

end

end Submission.Obl.k4_narrow_projected_row_parents
