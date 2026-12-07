-- Adapted from: here:o019
import Submission.Lib.FloerChainAlgebra.FilteredChains
import Submission.Lib.FloerChainAlgebra.CupTower

/-! # Nonzero triple-cup towers and filtration of chain representatives

The periodic cup complex provides nonboundary cycles in one parity. Once a
geometric comparison supplies a Floer cycle, the filtered chain construction
turns a bound on continuation matrix entries into a bound on its class. -/

noncomputable section
namespace Submission.Lib.FloerChainAlgebra.CupComplex

/-- Arbitrarily negative total degrees survive a fixed grading shift. -/
theorem tripleCup_unbounded_below {K W : Type*} [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ω : ⋀[K]^3 W)
    (shift cutoff : ℤ) : ∃ k : ℤ, k + shift < cutoff ∧
      ∃ z : (i : ℕ) → (⋀[K]^i W), Homogeneous k z ∧
        differential (tripleCup ω) z = 0 ∧ ∀ w, differential (tripleCup ω) w ≠ z := by
  obtain ⟨p, hp⟩ := tripleCup_tower ω
  let m := min 0 (cutoff - shift - p - 1)
  refine ⟨p + 2*m, ?_, hp _ ⟨m, by ring⟩⟩
  have h₁ : m ≤ 0 := min_le_left ..
  have h₂ : m ≤ cutoff - shift - p - 1 := min_le_right ..
  omega

end Submission.Lib.FloerChainAlgebra.CupComplex
