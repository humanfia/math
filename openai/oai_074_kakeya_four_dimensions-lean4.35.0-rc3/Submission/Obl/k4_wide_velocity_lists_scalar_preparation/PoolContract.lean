import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Model

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter

namespace Data

variable {α : Type} [MeasurableSpace α]

/-- The required output of original-history pruning and palette pooling. -/
def Pooling (cfg : Data α) (r v m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ f : ListFrame cfg k r v m ε,
    ∃ law : Measure (α × ℝ), law ≤ f.law ∧
      ENNReal.ofReal (cfg.N k ^ (-ε) / 2) ≤ law univ ∧
      ∃ terminal : Finset ((Fin 2 → ℤ) × ℤ),
        (terminal.card : ℝ) * (cfg.N k ^ (-m)) ^ 2 ≤
          54 * cfg.K k * cfg.N k ^ (2 * ε) * cfg.N k ^ (cfg.d * v) ∧
        ∀ᵐ p ∂law,
          (scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)),
            ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-r - v)⌋) ∈ terminal

end Data

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
