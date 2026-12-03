import Submission.Lib.RankedDilation
import Submission.Obl.E197__realizes_backward_limit_on_retained_phases.Diagonal

open Submission.Lib.RankedDilation

theorem Submission.E197.realizes_backward_limit_on_retained_phases :
    ∀ (e : Bool → ℕ → ℕ) (m : Model) (P : Law), AvoidingPartition e → m.Full e →
      Accumulates m.law P → ∃ (N : ℕ → ℝ) (s : ℕ → ℕ), StrictMono s ∧
        (∀ j, ∃ k : ℕ, N j = (2 : ℝ)^k) ∧
        (⟨N, m.frequency ∘ s, m.group, m.shift, m.haar, P, m.ordinaryCoordinate⟩ : Model).Realizes e :=
  Submission.Obl.E197__realizes_backward_limit_on_retained_phases.realizes_on_old_phases
