import Submission.Obl.k4_wide_three_layer_scalar_inputs.Support.NativeConsensus
import Submission.Obl.k4_wide_three_layer_scalar_inputs.Support.NativeIndexProof

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs.Support

open MeasureTheory
open Submission.Obl.k4_critical_conditional_row_preparation

namespace ComparedBlock

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {s u v M H θ : ℝ}

/-- The complete native construction at one index, using only the
original prepared hypotheses, the local field, and real scalar budgets. -/
theorem native_index_of_budget (hv : cfg.Valid)
    (CB : ComparedBlock cfg k s u v (cfg.N k ^ (-M)) H)
    (E : NativeIndexScales)
    (num : NativeIndexBudget (cfg.N k) (cfg.K k) cfg.d cfg.S cfg.κ
      s u v M H CB.frame.q θ E)
    (hF : Field.FieldAt cfg.S E.C₀ E.A (nativeTau cfg.d u) E.εF E.η (cfg.N k))
    (hcap : CapsAt cfg k E.R) (hB : BlocksAt cfg k s E.R)
    (hBe : BlocksAt cfg k E.se E.R)
    (hnest : ∀ j : Fin (cfg.n k E.se), ∃ h : Fin (cfg.n k s),
      cfg.A k E.se j ⊆ cfg.A k s h ∧
        Data.I (cfg.T k E.se) (cfg.j k E.se j) ⊆ Data.I (cfg.T k s) (cfg.j k s h)) :
    Submission.Obl.k4_wide_three_layer_scalar_inputs.Data.ExtractionAt
      cfg k θ s v E.m E.J := by
  obtain ⟨F⟩ := CB.native_consensus E hv num hcap hB hBe hnest
  exact CB.native_index_after_consensus hv E num hF hcap hB hBe hnest F

end ComparedBlock

end Submission.Obl.k4_wide_three_layer_scalar_inputs.Support
