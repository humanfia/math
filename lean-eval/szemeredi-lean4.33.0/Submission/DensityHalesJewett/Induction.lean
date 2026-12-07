import Submission.DensityHalesJewett.Increment

open Combinatorics

namespace Submission.Helpers

set_option maxHeartbeats 400000 in
theorem densityHalesJewettFor_succ (k : ℕ) (hk : 2 ≤ k)
    (hDHJ : DensityHalesJewettFor k) : DensityHalesJewettFor (k + 1) := by
  intro q hq
  have hdensity : (0 : ℚ) < (1 : ℚ) / q := by positivity
  obtain ⟨increment, hincrementPos, hincrement⟩ :=
    prescribedDensityIncrement k hk hDHJ ((1 : ℚ) / q) hdensity
  obtain ⟨iterations, hiterations⟩ := exists_nat_gt ((1 : ℚ) / increment)
  have hiterationsGain : (1 : ℚ) < iterations * increment := by
    exact (div_lt_iff₀ hincrementPos).mp hiterations
  let dimension : ℕ → ℕ := fun steps => Nat.rec 1
    (fun _ previous => Classical.choose (hincrement previous)) steps
  have hdimensionSucc (steps : ℕ) :
      dimension (steps + 1) = Classical.choose (hincrement (dimension steps)) := by
    rfl
  have hdimensionProperty (steps : ℕ) :
      ∀ n : ℕ, dimension (steps + 1) ≤ n →
        ∀ words : Finset (Fin n → Fin (k + 1)),
          (1 : ℚ) / q ≤ wordDensity (k + 1) n words → LineFree words →
            HasPrescribedDensityIncrement k (dimension steps) n
              ((1 : ℚ) / q) increment words := by
    rw [hdimensionSucc]
    exact Classical.choose_spec (hincrement (dimension steps))
  have hiterate : ∀ steps : ℕ,
      ∀ words : Finset (Fin (dimension steps) → Fin (k + 1)),
        (1 : ℚ) / q ≤ wordDensity (k + 1) (dimension steps) words →
          LineFree words →
            ∃ final : Finset (Fin (dimension 0) → Fin (k + 1)),
              LineFree final ∧
                wordDensity (k + 1) (dimension steps) words +
                    steps * increment ≤
                  wordDensity (k + 1) (dimension 0) final := by
    intro steps
    induction steps with
    | zero =>
        intro words hdense hfree
        exact ⟨words, hfree, by simp⟩
    | succ steps ih =>
        intro words hdense hfree
        obtain ⟨subspace, hsubspace⟩ :=
          hdimensionProperty steps (dimension (steps + 1)) (le_refl _) words hdense hfree
        let pulled := subspacePullback subspace words
        have hpulledFree : LineFree pulled :=
          lineFree_subspacePullback subspace words hfree
        have hpulledDense : (1 : ℚ) / q ≤
            wordDensity (k + 1) (dimension steps) pulled := by
          exact hdense.trans
            (le_trans (le_add_of_nonneg_right hincrementPos.le) hsubspace)
        obtain ⟨final, hfinalFree, hfinalDensity⟩ :=
          ih pulled hpulledDense hpulledFree
        refine ⟨final, hfinalFree, ?_⟩
        dsimp only [pulled] at hsubspace hfinalDensity ⊢
        push_cast
        nlinarith
  refine ⟨dimension iterations, fun words hdense => ?_⟩
  by_contra hline
  obtain ⟨final, hfinalFree, hfinalDensity⟩ := hiterate iterations words
    ((reciprocal_le_wordDensity_iff (k + 1) (dimension iterations) q
      (by omega) hq words).2 hdense) hline
  have hfinalUpper :=
    wordDensity_le_one (k + 1) (dimension 0) (by omega) final
  have hstartNonneg : 0 ≤
      wordDensity (k + 1) (dimension iterations) words := by
    unfold wordDensity
    positivity
  nlinarith

theorem densityHalesJewettFor (k : ℕ) (hk : 2 ≤ k) :
    DensityHalesJewettFor k := by
  induction k, hk using Nat.le_induction with
  | base => exact binaryDensityHalesJewettFor
  | succ k hk ih => exact densityHalesJewettFor_succ k hk ih

theorem densityHalesJewett (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    DensityHalesJewett k q :=
  densityHalesJewettFor k hk q hq

end Submission.Helpers
